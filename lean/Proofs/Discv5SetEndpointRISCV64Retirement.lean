import Proofs.Discv5SetEndpointRISCV64DataStep

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)

theorem retire_after_execute {s exec : Machine} {pc next : Address} {width : Nat}
    {ins : instruction} (atPC : s.regs.get? .PC = some pc)
    (result : (execute ins).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) exec) (atNext : exec.regs.get? .nextPC = some next) :
    (retireDecoded width ins).run s = .ok true (put exec .PC next) := by
  have fetchPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded,run_bind,fetchPC,run_next_pc,result,
    run_tick _ _ atNext,run_pure]

theorem execute_before_retire {s t : Machine} {pc : Address} {width : Nat}
    {ins : instruction} (atPC : s.regs.get? .PC = some pc)
    (retired : (retireDecoded width ins).run s = .ok true t) :
    ∃ exec next, (execute ins).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) exec ∧ exec.regs.get? .nextPC = some next ∧
      t = put exec .PC next := by
  have fetchPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded,run_bind,fetchPC,run_next_pc] at retired
  cases effect : (execute ins).run (put s .nextPC (pc + BitVec.ofNat 64 width)) with
  | error e current => simp [effect] at retired
  | ok value exec =>
    rw [effect] at retired
    cases value <;> simp only [run_pure] at retired
    all_goals try (simp at retired; done)
    case Retire_Success successUnit =>
      cases successUnit
      cases nextAt : exec.regs.get? .nextPC with
      | none =>
        have readNext : (readReg .nextPC).run exec = .error .Unreachable exec := by
          unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
          rw [run_bind]
          have getState : (get : SailM Machine).run exec = .ok exec exec := rfl
          simp only [getState,nextAt]
          rfl
        simp [tick_pc,run_bind,readNext] at retired
      | some next =>
        simp only [run_bind,run_tick _ _ nextAt,run_pure] at retired
        exact ⟨exec,next,rfl,nextAt,(EStateM.Result.ok.inj retired).2.symm⟩


end Discv5.SetEndpoint.RISCV64
