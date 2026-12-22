import ImportedProofs.Secp256k1Sign.StepSurveyLoanX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope} {K L : Word → Prop} {x v : Cpu} {tr : Report}

theorem SurveyLoan.slot (h : SurveyLoan scope s i) :
    SpanLoan scope true (s.regs.rsp-72) 8 :=
  h.stack.at_address (k := 8) (by decide) (by bv_omega)

theorem SurveyLoan.counter (h : SurveyLoan scope s i) :
    SpanLoan scope true (s.regs.rsp-72+8) 8 :=
  h.stack.at_address (k := 16) (by decide) (by bv_omega)

theorem SurveyLoan.opening (h : SurveyLoan scope s i)
    (a : Permit P L K l A base s i) : RowsLoan scope (openingData s i) := by
  rw [a.opening,openingRows]
  refine (h.save.append ?_).append ?_
  · simp [RowsLoan,RowLoan,DataLoan]
    exact h.scratch
  split
  · simp [RowsLoan]
  next room =>
    have data := h.header (Nat.le_of_not_lt room)
    simp [RowsLoan,RowLoan,DataLoan]
    exact ⟨data.slice 8 (by decide),data.slice 16 (by decide),h.slot,h.counter⟩

theorem SurveyLoan.key (h : SurveyLoan scope s i) (log : Option NameTrace) :
    RowsLoan scope (nameRows (s.regs.rsp-72) log) := by
  rcases log with _ | ⟨calls,ops⟩
  · simp [RowsLoan,nameRows]
  · unfold nameRows
    refine RowsLoan.append ?_ (.empty _)
    simp [RowsLoan,RowLoan,DataLoan]
    exact h.stack.at_address (k := 0) (by decide) (by bv_omega)

theorem SurveyLoan.budget (h : SurveyLoan scope s i)
    (one : Observed P L K l A base s t x v i tr) :
    RowsLoan scope (budgetView s tr.budget) := by
  have budget := one.budget
  unfold BudgetLog at budget
  split at budget
  · rw [budget]; exact fun _ hit => by cases hit
  next room =>
    unfold budgetView budgetRows
    apply RowsLoan.take
    simp [RowsLoan,RowLoan,DataLoan]
    exact ⟨h.actions (Nat.le_of_not_lt room),h.counter.read⟩

theorem SurveyLoan.advance (h : SurveyLoan scope s i)
    (one : Observed P L K l A base s t x v i tr) :
    ∀ rows ∈ advanceRows (s.regs.rsp-72) tr.step.checks, RowsLoan scope rows := by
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
    exact ⟨word,h.counter.read,h.counter⟩

end Discv5.Step.X86_64
