import ImportedProofs.Secp256k1Sign.StepJointRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Crypto.Baseline (BorrowScope)
variable {K L : Word → Prop} {x v : CPU} {tr : Report} {scope : BorrowScope}

/-- Instructions issued by the Step caller and its inline validation schedule.
    The owned-key work is included. Other callees have their own budgets. -/
def LocalTrace.cost (log : LocalTrace) (i : Input) :=
  log.report.preflightCost i + log.setup.length + (log.loop.map List.length).sum +
    log.finish.length + log.boundary.leave.length

def LocalTrace.bounded (log : LocalTrace) (i : Input) :=
  log.cost i ≤ 80 + (i.count/16+1)*721 ∧
    log.report.step.calls.length ≤ i.count/16+3 ∧
    log.report.loop.length ≤ i.count/16+1 ∧
    log.report.step.checks.length ≤ i.count/16+1

private theorem iteration_limit (xs : List Iteration)
    (lim : ∀ it ∈ xs, BoundedRows scope (iterationRows it)) :
    ((xs.map iterationRows).map List.length).sum ≤ xs.length*19 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := (lim a (by simp)).2
    have rest := ih (fun v h => lim v (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem setup_limit (s : CPU) (len : Nat) :
    (setupRows s len).length ≤ 18 := by
  simp [setupRows,clockRows,callRows,queueRows,timeRows,storeRows]

theorem Observed.local_bound (one : Observed P L K l base s t x v i tr)
    (a : Permit P L K l base s i) (loans : Loans scope s i) :
    (localTrace s x i tr).bounded i := by
  obtain ⟨checks,_,loop,calls⟩ := one.bound
  refine ⟨?_,calls,loop,checks⟩
  have total := iteration_limit _ (one.loop_safe a loans.survey)
  have first := one.preflight_bound
  have setup := setup_limit s tr.step.clock.length
  have tail : (tailRows).length = 5 := rfl
  have leave : (restoreRows (s.reg 2 - 112)).length ≤ 16 := by
    change (15 : Nat) ≤ 16
    decide
  simp only [LocalTrace.cost,localTrace,boundaryRows,one.record.run.restore a]
  split
  · omega
  · simp only [List.length_nil]; omega

end Discv5.Step.RISCV64
