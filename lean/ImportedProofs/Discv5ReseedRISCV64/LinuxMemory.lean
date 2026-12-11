import ImportedProofs.Discv5ReseedRISCV64.LinuxControl
import Proofs.Discv5ENREndpointRISCV64RAM
import Proofs.Discv5StoreBERISCV64RAM

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (LinuxMapping mappedBytes OrdinaryRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

def readView (m : Memory) (executable readable : Addr → Prop) : LinuxMapping :=
  ⟨m.read8, executable, readable⟩

theorem readView_bytes (m : Memory) (executable readable : Addr → Prop) (a : Addr) (n : Nat) :
    mappedBytes (readView m executable readable) a n = readValue m a n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    simp only [mappedBytes, readValue]
    rw [readView_bytes m executable readable (a+1#64) (n+1)]
    rfl

structure LinuxDataProfile (m : RegisterMachine) : Prop where
  user : m.regs.get? .cur_privilege = some .User
  status : ∃ status, m.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  translated : ∃ mode, (translationMode .User).run m = .ok mode m

theorem readVirtual {m : RegisterMachine} {s : CPU}
    (profile : LinuxDataProfile m) (x r : Reg) (delta : BitVec 12) (w : Width)
    (executable readable : Addr → Prop)
    (transformed : (get_transformed_data_addr (.Regidx x) (delta.signExtend 64) (.Load .Data) w.bytes).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg x + delta.signExtend 64))) m)
    (loan : OrdinaryRead (readView s.mem executable readable) m (s.reg x + delta.signExtend 64)
      w.bytes (.Load .Data))
    (alignment : (s.reg x + delta.signExtend 64).toNat % w.bytes = 0) :
    (execute_LOAD delta (.Regidx x) (.Regidx r) (w == .byte) w.bytes).run m =
      .ok (.Retire_Success ()) (writeGpr m r (w.load s.mem (s.reg x + delta.signExtend 64))) := by
  obtain ⟨status, atStatus, mprv⟩ := profile.status
  obtain ⟨mode, modeRun⟩ := profile.translated
  let a := s.reg x + delta.signExtend 64
  have nativeRead : (vmem_read_addr (.Virtaddr a) w.bytes (.Load .Data) false false false).run m =
      .ok (.Ok (mappedBytes (readView s.mem executable readable) a w.bytes)) m := by
    cases w
    · exact Discv5.RISCV64.LinuxRAM.byte_vmem_from_RAM status mode atStatus mprv profile.user modeRun loan
    · exact Discv5.ENREndpoint.RISCV64.dword_vmem_from_RAM status mode atStatus mprv profile.user modeRun loan alignment
    · exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv profile.user modeRun loan alignment
  rw [readView_bytes] at nativeRead
  have read : (vmem_read (.Regidx x) (delta.signExtend 64) w.bytes (.Load .Data) false false false).run m =
      .ok (.Ok (readValue s.mem a w.bytes)) m := by
    simp only [EStateM.run, a] at transformed nativeRead
    simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, transformed, nativeRead, a]
  have written := run_writeGpr m r (extend_value (w == .byte) (readValue s.mem a w.bytes))
  have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
  simp only [EStateM.run] at read written
  have value : extend_value (w == .byte) (readValue s.mem a w.bytes) = w.load s.mem a := by
    cases w <;> simp [Width.bytes, Width.load, readValue_one, readValue_four, readValue_eight,
      extend_value, sign_extend, zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend]
  rw [← value]
  simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, written,
    RETIRE_SUCCESS]

open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM virtualWrite4 virtualWrite8)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM virtualByteWrite)

def NativeWrite (m : RegisterMachine) (a : Addr) (value : Addr) : Width → RegisterMachine
  | .byte => patchRAM m a (value.setWidth 8)
  | .word => writeRAM m a 4 (value.setWidth 32)
  | .double => writeRAM m a 8 value

def OrdinaryScalarWrite (m : RegisterMachine) (address physical : Addr) : Width → Prop
  | .byte => OrdinaryByteWrite m address physical
  | .word => OrdinaryWrite m address physical 4
  | .double => OrdinaryWrite m address physical 8

theorem NativeWrite.regs (m : RegisterMachine) (a : Addr) (value : Addr) (w : Width) :
    (NativeWrite m a value w).regs = m.regs := by cases w <;> rfl

theorem storeVirtual {m : RegisterMachine} {s : CPU} (registers : RegistersAgree m s)
    (x r : Reg) (delta : BitVec 12) (w : Width) (physical : Addr)
    (transformed : (get_transformed_data_addr (.Regidx x) (delta.signExtend 64) (.Store .Data) w.bytes).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg x + delta.signExtend 64))) m)
    (loan : OrdinaryScalarWrite m (s.reg x + delta.signExtend 64) physical w)
    (alignment : (s.reg x + delta.signExtend 64).toNat % w.bytes = 0) :
    (execute_STORE delta (.Regidx r) (.Regidx x) w.bytes).run m =
      .ok (.Retire_Success ()) (NativeWrite m physical (s.reg r) w) := by
  let a := s.reg x + delta.signExtend 64
  let v := (s.reg r).setWidth (8 * w.bytes)
  have native : (vmem_write_addr (.Virtaddr a) w.bytes v (.Store .Data) false false false).run m =
      .ok (.Ok true) (NativeWrite m physical (s.reg r) w) := by
    cases w
    · exact virtualByteWrite loan v
    · exact virtualWrite4 loan alignment v
    · simpa [v, Width.bytes, NativeWrite] using virtualWrite8 loan alignment (s.reg r)
  have write : (vmem_write (.Regidx x) (delta.signExtend 64) w.bytes v (.Store .Data) false false false).run m =
      .ok (.Ok true) (NativeWrite m physical (s.reg r) w) := by
    simp only [EStateM.run, a] at transformed native
    simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, transformed, native]
  have read := run_readGpr m s registers r
  have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
  have extract : (Sail.BitVec.extractLsb (s.reg r) (((w.bytes : Int) * 8) - 1).toNat 0).setWidth
      (8 * w.bytes) = v := by
    cases w <;> simp [Width.bytes, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb', v]
  simp only [EStateM.run] at write read
  simp [execute_STORE, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, extract, write,
    RETIRE_SUCCESS]


end Discv5.Reseed.RISCV64
