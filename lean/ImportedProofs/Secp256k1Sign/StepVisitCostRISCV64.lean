import ImportedProofs.Secp256k1Sign.StepNameLimitRISCV64
import ImportedProofs.Secp256k1Sign.StepReportRISCV64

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

variable {x v : CPU} {L K : Word → Prop} {tr : Report}

def nameCost : Option NameTrace → Nat
  | none => 0
  | some (visits,ops) => 1 + visits.length + ops.length

def Report.preflightCost (tr : Report) (i : Input) :=
  prepare.length + scratchTest.length + (if i.scratch < 65536 then 0 else rangeCode.length) +
  (tr.rows.map List.length).sum + (tr.names.map nameCost).sum +
  (tr.step.checks.length-1)*nextCode.length + tr.budget.length

theorem Observed.limits (h : Observed P L K l base s t x v i tr) :
    (∀ c ∈ tr.step.checks, c.instructions.length ≤ 42) ∧
    (∀ a ∈ tr.names, NameLimit a) ∧ tr.budget.length ≤ 12 := by
  have names := h.names
  have budget := h.budget
  unfold NameScan at names
  unfold BudgetLog at budget
  split at names
  next short =>
    rw [if_pos short] at budget
    simp [names.2.1,names.2.2,budget]
  next enough =>
    rw [if_neg enough] at budget
    obtain ⟨_,_,_,walk,_⟩ := names
    obtain ⟨_,_,_,_,_,ops,_⟩ := budget
    exact ⟨walk.limits.1,walk.limits.2,by rw [ops]; exact budget_bound _⟩

private theorem sum_limit {α : Type} (cost : α → Nat) (xs : List α) (k : Nat)
    (lim : ∀ x ∈ xs, cost x ≤ k) : (xs.map cost).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp lim
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih tail) head

theorem Observed.preflight_bound (h : Observed P L K l base s t x v i tr) :
    tr.preflightCost i ≤ 40 + (i.count/16+1)*702 := by
  obtain ⟨size,count,_⟩ := h.bound
  obtain ⟨visit,keys,budget⟩ := h.limits
  have bodies := sum_limit (fun c : Checkpoint => c.instructions.length) _ _ visit
  have names := sum_limit nameCost tr.names 656 (by
    intro a ha
    have good := keys a ha
    rcases a with _ | ⟨calls,ops⟩
    · exact Nat.zero_le _
    · obtain ⟨calls,ops,_⟩ := good
      simp only [nameCost]; omega)
  have fixed : prepare.length + scratchTest.length + rangeCode.length ≤ 28 := by decide
  have nextSize : nextCode.length = 4 := rfl
  rw [Report.preflightCost,h.reads.lengths,nextSize]
  split <;> omega

end Discv5.Step.RISCV64
