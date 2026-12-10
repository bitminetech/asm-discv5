import Proofs.Discv5ShellCloseLinuxRISCV64Replay
import Proofs.Discv5ENREndpointRISCV64Memory

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (GPR Registers agrees setReg pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM virtualWrite8 writeRAM_outside)

set_option linter.unusedSimpArgs false

private theorem read_mapped {place : Placement} {initial s : Machine} {base origin : Address}
    (platform : LinuxBoundary place base origin initial) (stable : Stable place base initial s)
    (known : GPR.a0.read s = some origin) (alignment : origin.toNat % 8 = 0) :
    (vmem_read (.Regidx 10#5) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (found place s origin)) s := by
  have source : (get_transformed_data_addr (.Regidx 10#5) 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr origin)) s := by
    have known := GPR.run_read s .a0 origin known
    change (rX_bits (.Regidx 10#5)).run s = .ok origin s at known
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, known,
      run_map, BitVec.add_zero, platform.unmasked s stable]
    try rfl
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := platform.dataProfile s stable
  have user : s.regs.get? .cur_privilege = some .User :=
    (stable.1.registers .cur_privilege rfl).trans platform.user
  have ram := (platform.loadRAM s stable).ordinary
  have nativeRead : (vmem_read_addr (.Virtaddr origin) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (found place s origin)) s :=
    Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram alignment
  simp only [EStateM.run] at source nativeRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeRead]

theorem run_load {place : Placement} {initial s : Machine} {base origin : Address}
    (platform : LinuxBoundary place base origin initial) (stable : Stable place base initial s)
    (known : GPR.a0.read s = some origin) (aligned : origin.toNat % 8 = 0) :
    (executeScalar (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8))).run s =
      .ok (.Retire_Success ()) (GPR.t0.write s (found place s origin)) := by
  have ram := read_mapped platform stable known aligned
  have limit : (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_LOAD, run_bind, limit,
    show sign_extend (m := 64) (0#12) = 0#64 from rfl, show Int.toNat (8 : Int) = 8 from rfl]
  rw [show (vmem_read (.Regidx 10#5) 0#64 (Int.toNat (8 : Int))
    (.Load .Data) false false false).run s = _ from ram]
  dsimp only [run_bind]
  have data (value : BitVec 64) : extend_value false value = value := by
    change value.signExtend 64 = value
    simp
  let value : BitVec 64 := found place s origin
  have committed : (wX_bits (.Regidx 5) (extend_value false value)).run s =
      .ok () (GPR.t0.write s value) := by rw [data]; exact GPR.run_write s .t0 _
  have effect : ((wX_bits (.Regidx 5) (extend_value false value) >>= fun _ =>
      pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (GPR.t0.write s value) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  simpa only [value] using effect

set_option maxHeartbeats 3500000 in
private theorem write_mapped {place : Placement} {initial s : Machine} {base origin : Address}
    (platform : LinuxBoundary place base origin initial) (stable : Stable place base initial s)
    (known : GPR.a0.read s = some origin) (alignment : origin.toNat % 8 = 0) (value : Address) :
    (vmem_write (.Regidx 10#5) 0#64 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing origin) 8 value) := by
  have ram := platform.storeRAM s stable
  have source : (get_transformed_data_addr (.Regidx 10#5) 0#64 (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr origin)) s := by
    have known := GPR.run_read s .a0 origin known
    change (rX_bits (.Regidx 10#5)).run s = .ok origin s at known
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, known,
      run_map, BitVec.add_zero, ram.unmasked]
    try rfl
  have nativeWrite : (vmem_write_addr (.Virtaddr origin) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing origin) 8 value) := virtualWrite8 ram alignment value
  simp only [EStateM.run] at source nativeWrite
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeWrite]

theorem run_store {place : Placement} {initial s : Machine} {base origin value : Address}
    (platform : LinuxBoundary place base origin initial) (stable : Stable place base initial s)
    (dest : GPR.a0.read s = some origin) (source : GPR.t1.read s = some value)
    (aligned : origin.toNat % 8 = 0) :
    (executeScalar (.STORE (0#12, .Regidx 6#5, .Regidx 10#5, 8))).run s =
      .ok (.Retire_Success ()) (writeRAM s (place.backing origin) 8 value) := by
  have writes := write_mapped platform stable dest aligned value
  have assertion : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = value := by
    change ((value.extractLsb' 0 64).setWidth 64) = value
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    rfl
  have read := GPR.run_read s .t1 value source
  change (rX_bits (.Regidx 6#5)).run s = .ok value s at read
  simp only [executeScalar, execute_STORE, run_bind, run_pure,
    show Int.toNat (8 : Int) = 8 from rfl, assertion, read,
    show sign_extend (m := 64) (0#12) = 0#64 from rfl]
  erw [low, writes]
  rfl

end Discv5.ShellClose.LinuxRISCV64
