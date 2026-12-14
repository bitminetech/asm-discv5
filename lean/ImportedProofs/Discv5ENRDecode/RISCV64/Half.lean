import ImportedProofs.Discv5SendWhoareyouRISCV64.UserProjected
import Proofs.Discv5RequestMessageRISCV64HalfRead
import Models.Discv5LogDistanceRISCV64

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.SendWhoareyou.RISCV64 (userRegisters)

def readHalf (s : CPU) (b : Reg) (imm : BitVec 12) :=
  readValue s.mem (s.reg b + imm.signExtend 64) 2

/-- Additional mapping obligation for the two-byte key literals. -/
structure HalfData (layout : TranslatedMemory) (m : RegisterMachine) (s : CPU) : Prop where
  load : ∀ b (imm : BitVec 12), let p := s.reg b + imm.signExtend 64
    p.toNat % 2 = 0 → s.mem.canRead p 2 = true →
    (get_transformed_data_addr (.Regidx b) (imm.signExtend 64) (.Load .Data) 2).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr p)) m ∧ VirtualRead layout m s.mem p 2 (.Load .Data)

theorem userHalf {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s)
    (data : VirtualData layout (setNextPC m (s.advance 4).pc) s)
    (half : HalfData layout (setNextPC m (s.advance 4).pc) s)
    (b d : Reg) (imm : BitVec 12)
    (aligned : (s.reg b + imm.signExtend 64).toNat % 2 = 0)
    (permitted : s.mem.canRead (s.reg b + imm.signExtend 64) 2 = true) :
    VirtualRetires layout m 4 (.LOAD (imm, .Regidx b, .Regidx d, true, 2))
      ((s.advance 4).put d ((readHalf s b imm).zeroExtend 64)) := by
  let next := setNextPC m (s.advance 4).pc
  let a := s.reg b + imm.signExtend 64
  obtain ⟨addr, loan⟩ := half.load b imm aligned permitted
  obtain ⟨status, atStatus, mprv⟩ := data.profile.status
  obtain ⟨mode, modeRun⟩ := data.profile.translated
  have nativeRead : (vmem_read_addr (.Virtaddr a) 2 (.Load .Data) false false false).run next =
      .ok (.Ok (mappedBytes (readView s.mem layout.observed layout.observed) a 2)) next :=
    Discv5.RequestMessage.RISCV64.half_vmem_from_RAM status mode atStatus mprv data.profile.user modeRun loan.ordinary aligned
  rw [readView_bytes] at nativeRead
  change (get_transformed_data_addr (.Regidx b) (imm.signExtend 64) (.Load .Data) 2).run next =
    .ok (.Ext_DataAddr_OK (.Virtaddr a)) next at addr
  have read : (vmem_read (.Regidx b) (imm.signExtend 64) 2 (.Load .Data) false false false).run next =
      .ok (.Ok (readValue s.mem a 2)) next := by
    simp only [EStateM.run, a] at addr nativeRead
    simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, addr, nativeRead, a]
  have written := run_writeGpr next d (extend_value true (readValue s.mem a 2))
  have value : extend_value true (readValue s.mem a 2) = (readValue s.mem a 2).zeroExtend 64 := rfl
  simp only [EStateM.run] at read written
  have executed : (executeSupported (.LOAD (imm, .Regidx b, .Regidx d, true, 2))).run next =
      .ok (.Retire_Success ()) (writeGpr next d ((readValue s.mem a 2).zeroExtend 64)) := by
    change (execute_LOAD imm (.Regidx b) (.Regidx d) true 2).run next = _
    rw [← value]
    simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.assert, show 2 ≤ Functions.xlen_bytes by decide, sign_extend, Sail.BitVec.signExtend,
      read, written, RETIRE_SUCCESS]
  exact userRegisters view rfl (retireGprEffects m s view.regs 4 _ d _ executed)

theorem userORI {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d b : Reg) (imm : BitVec 12) :
    VirtualRetires layout m 4 (.ITYPE (imm, .Regidx b, .Regidx d, .ORI))
      ((s.advance 4).put d (s.reg b ||| imm.signExtend 64)) :=
  userRegisters view rfl (retireGprEffects m s view.regs 4 (.ITYPE (imm, .Regidx b, .Regidx d, .ORI)) d _
    (run_ITYPE _ s (view.regs.next _) d b imm .ORI))

end Discv5.ENRDecode.RISCV64
