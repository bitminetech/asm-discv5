import Proofs.Discv5IPFitsX86_64Contract

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

private theorem grant_loan {g : Grants} {s : Cpu} {e : Access} {a : Val} (allow : Granted g s e)
    (touched : Touches e a) : ∃ loan ∈ loans s, loan.Contains a := by
  rcases touched with ⟨i, hi, rfl⟩ | ⟨p, n, i, eq, hi, rfl⟩ | ⟨p, n, i, eq, hi, rfl⟩
  · rcases allow.1.1 with code | code | code
    · exact ⟨callerCode s, by simp [loans, codeLoans], code i hi⟩
    · exact ⟨lanCode s, by simp [loans, codeLoans], code i hi⟩
    · exact ⟨prefixCode s, by simp [loans, codeLoans], code i hi⟩
  · rcases (allow.2.1 p n eq).1 i hi with read | read | read | read | read | read
    · exact ⟨contextLoan s, by simp [loans, inputLoans], read⟩
    · exact ⟨candidateLoan s, by simp [loans, inputLoans], read⟩
    · exact ⟨policyLoan s, by simp [loans, inputLoans], read⟩
    · exact ⟨tableLoan s, by simp [loans, inputLoans], read⟩
    · exact ⟨stack s, by simp [loans], read⟩
    · exact ⟨returnSlot s, by simp [loans, inputLoans], read⟩
  · exact ⟨stack s, by simp [loans], (allow.2.2 p n eq).1 i hi⟩

private theorem safe_pair {ga gb : Grants} {a b : Cpu} {e f : Access}
    (separate : ∀ loan ∈ loans b, loan.Disjoint (stack a)) (left : Granted ga a e) (right : Granted gb b f) :
    NoPeerConflict e f := by
  intro p width i writes offset peer
  obtain ⟨loan, allowed, touches⟩ := grant_loan right peer
  exact separate loan allowed _ touches ((left.2.2 p width writes).1 i offset)

theorem concurrent_from_grants {ga gb : Grants} {a b af bf : Cpu} {left right : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (separate : SeparateInvocations a b)
    (first : Completed a af left) (second : Completed b bf right)
    (allowA : ∀ e ∈ left, Granted ga a e) (allowB : ∀ e ∈ right, Granted gb b e) :
    (∀ e ∈ left, ∀ f ∈ right, NoPeerConflict e f ∧ NoPeerConflict f e) ∧
      PrivateFrame a af ∧ PrivateFrame b bf := by
  refine ⟨?_, (completed_frame ea first).2.2, (completed_frame eb second).2.2⟩
  intro e inA f inB
  exact ⟨safe_pair separate.2 (allowA e inA) (allowB f inB),
    safe_pair separate.1 (allowB f inB) (allowA e inA)⟩

end Discv5.IPFits.X86_64
