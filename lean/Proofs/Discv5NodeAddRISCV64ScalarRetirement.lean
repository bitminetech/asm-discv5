import Proofs.Discv5NodeAddRISCV64Decode
import Proofs.Discv5SetEndpointRISCV64Retirement

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

abbrev retireScalar (width : Nat) (operation : SailM ExecutionResult) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← operation with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

theorem successful_scalar_retirement {s t : Machine} {pc : Address} {width : Nat}
    {operation : SailM ExecutionResult} (atPC : s.regs.get? .PC = some pc)
    (retired : (retireScalar width operation).run s = .ok true t) :
    ∃ exec next, operation.run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) exec ∧ exec.regs.get? .nextPC = some next ∧
      t = put exec .PC next := by
  have fetchPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireScalar,run_bind,fetchPC,run_next_pc] at retired
  cases effect : operation.run (put s .nextPC (pc + BitVec.ofNat 64 width)) with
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
        simp [tick_pc,readNext] at retired
      | some next =>
        simp only [run_bind,run_tick _ _ nextAt,run_pure] at retired
        exact ⟨exec,next,rfl,nextAt,(EStateM.Result.ok.inj retired).2.symm⟩

end Discv5.NodeAdd.RISCV64
