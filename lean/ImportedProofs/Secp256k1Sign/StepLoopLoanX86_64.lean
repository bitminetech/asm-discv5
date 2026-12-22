import ImportedProofs.Secp256k1Sign.StepIterationRowsX86_64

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

def BoundedRows (scope : BorrowScope) (data : ReadRows) :=
  RowsLoan scope data ∧ data.length ≤ 19

theorem SurveyLoan.iteration (h : SurveyLoan scope s i)
    (loop target cursor kind : Word)
    (sz : SpanLoan scope false cursor 8) (tag : SpanLoan scope false (cursor+8) 8) :
    BoundedRows scope (pollRows (s.regs.rsp - 72) ++
      (issueRows (s.regs.rsp - 72) cursor ++ List.replicate (decisions kind).length (some []) ++
        continueRows (s.regs.rsp - 72) loop target)) := by
  have cost := (decisions_data s kind).2
  constructor
  · refine RowsLoan.append ?_ ((RowsLoan.append ?_ (.empty _)).append ?_)
    · simp [pollRows,RowsLoan,RowLoan,DataLoan]
      exact h.slot.read
    · simp [issueRows,RowsLoan,RowLoan,DataLoan]
      have localSlot : SpanLoan scope true (s.regs.rsp-72+16) 8 :=
        h.stack.at_address (k := 24) (by decide) (by bv_omega)
      exact ⟨localSlot,sz,localSlot.read,tag⟩
    · unfold continueRows
      split
      · simp [RowsLoan]
      · apply RowsLoan.append h.push
        simp [RowsLoan,RowLoan]
  · unfold continueRows
    split <;> simp [issueRows,pollRows,callRows] <;> omega

theorem SurveyLoan.schedule (h : SurveyLoan scope s i) (room : 65536 ≤ i.scratch)
    {endAddr : Word} (endEq : endAddr.toNat = (start (testedScratch s)).toNat + i.count)
    (checked : Checked i.events p n es) (le : n ≤ i.count) :
    ∀ j ∈ tourSchedule base (s.regs.rsp - 72) work endAddr i.node i.events n es,
      BoundedRows scope (iterationRows j) := by
  induction checked with
  | nil =>
    intro j hj
    rw [tourSchedule,List.mem_singleton] at hj
    subst j
    simp [BoundedRows,iterationRows,pollRows,RowsLoan,RowLoan,DataLoan]
    exact h.slot.read
  | @cons p n es e _ size _ _ _ ih =>
    intro j hj
    rw [tourSchedule,List.mem_cons] at hj
    rcases hj with rfl | later
    · let a := endAddr - BitVec.ofNat 64 (e.size+n)
      have addr : a = start (testedScratch s) + BitVec.ofNat 64 (i.count-(e.size+n)) := by
        apply BitVec.eq_of_toNat_eq
        have lt := endAddr.isLt
        simp only [a,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
        omega
      have data := h.stream room
      have sz := data.at_address (k := i.count-(e.size+n)) (by omega) addr
      have tag : SpanLoan scope false (a+8) 8 := by
        apply data.at_address (k := i.count-(e.size+n)+8) (by omega)
        rw [addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
      simp only [iterationRows,List.length_append,show issue.length = 5 from rfl,
        Nat.add_sub_cancel_left]
      exact h.iteration _ _ _ _ sz tag
    · rw [Nat.add_sub_cancel_left] at later
      exact ih (by omega) j later

theorem Observed.loop_safe (one : Observed P L K l A base s t x v i tr)
    (a : Permit P L K l A base s i) (h : SurveyLoan scope s i) :
    ∀ j ∈ tr.loop, BoundedRows scope (iterationRows j) := by
  have survey := one.record.run.survey
  rw [one.schedule,iterations]
  split
  next es ok =>
    obtain ⟨room,checked,_⟩ := (ready_iff _ _).mp ok
    rw [survey.stack]
    exact h.schedule room (survey.end_address a room) checked (Nat.le_refl _)
  all_goals simp

end Discv5.Step.X86_64
