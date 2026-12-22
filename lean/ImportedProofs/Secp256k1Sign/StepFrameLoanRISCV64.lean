import ImportedProofs.Secp256k1Sign.StepSurveyLoanRISCV64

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
variable {scope : BorrowScope} {K L : Word → Prop} {x v : CPU} {tr : Report}

theorem SurveyLoan.opening (h : SurveyLoan scope s i)
    (a : Permit P L K l base s i) : RowsLoan scope (openingData s i) := by
  rw [a.opening,openingRows]
  refine (h.save.append ?_).append ?_
  · simp [RowsLoan,RowLoan,DataLoan]
    exact h.scratch
  split
  · simp [RowsLoan]
  next room =>
    have data := h.header (Nat.le_of_not_lt room)
    simp [RowsLoan,RowLoan,DataLoan]
    exact ⟨data.slice 8 (by decide),data.slice 16 (by decide)⟩

theorem SurveyLoan.key (_h : SurveyLoan scope s i) (log : Option NameTrace) :
    RowsLoan scope (nameRows log) := by
  rcases log with _ | ⟨calls,ops⟩
  · simp [RowsLoan,nameRows]
  · unfold nameRows
    refine RowsLoan.append ?_ (.empty _)
    simp [RowsLoan,RowLoan,DataLoan]

theorem SurveyLoan.budget (h : SurveyLoan scope s i)
    (one : Observed P L K l base s t x v i tr) :
    RowsLoan scope (budgetView s tr.budget) := by
  have budget := one.budget
  unfold BudgetLog at budget
  split at budget
  · rw [budget]; exact fun _ hit => by cases hit
  next room =>
    unfold budgetView budgetRows
    apply RowsLoan.take
    simp [RowsLoan,RowLoan,DataLoan]
    exact h.actions (Nat.le_of_not_lt room)

theorem SurveyLoan.advance (h : SurveyLoan scope s i)
    (one : Observed P L K l base s t x v i tr) :
    ∀ rows ∈ advanceRows tr.step.checks, RowsLoan scope rows := by
  intro rows mem
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
  have check := one.record.validation
  unfold Inspection at check
  split at check
  · rw [check.2] at hit; cases hit
  next room =>
    obtain ⟨first,addr,_,walk,_⟩ := check
    obtain ⟨k,fit,eq⟩ := walk.next_inside first c hit
    rw [addr] at eq
    have word := (h.stream (Nat.le_of_not_lt room)).at_address fit eq
    simp [nextRows,RowsLoan,RowLoan,DataLoan]
    exact word

end Discv5.Step.RISCV64
