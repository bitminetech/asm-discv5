import Proofs.Discv5IPFitsARM64Public

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline

private theorem grant_loan {s : State} {e : Access} {a : Address} (allow : Granted s e)
    (touched : Touches e a) : ∃ loan ∈ loans s, loan.Contains a := by
  rcases touched with ⟨i, hi, rfl⟩ | ⟨p, n, i, eq, hi, rfl⟩ | ⟨p, n, i, eq, hi, rfl⟩
  · rcases allow.1.2 with code | code | code
    · exact ⟨callerCode s, by simp [loans], code i hi⟩
    · exact ⟨lanCode s, by simp [loans], code i hi⟩
    · exact ⟨prefixCode s, by simp [loans], code i hi⟩
  · rcases (allow.2.1 p n eq).2 with read | read | read | read | read
    · exact ⟨contextLoan s, by simp [loans], read i hi⟩
    · exact ⟨candidateLoan s, by simp [loans], read i hi⟩
    · exact ⟨policyLoan s, by simp [loans], read i hi⟩
    · exact ⟨tableLoan s, by simp [loans], read i hi⟩
    · exact ⟨stack s, by simp [loans], read i hi⟩
  · exact ⟨stack s, by simp [loans], (allow.2.2 p n eq).2 i hi⟩

private theorem safe_pair {a b : State} {e f : Access}
    (separate : ∀ loan ∈ loans b, loan.Disjoint (stack a)) (left : Granted a e) (right : Granted b f) :
    NoPeerConflict e f := by
  intro p width i writes offset peer
  obtain ⟨loan, allowed, touches⟩ := grant_loan right peer
  exact separate loan allowed _ touches ((left.2.2 p width writes).2 i offset)

/-- Every pair of retirements is race-free under shared immutable read loans and
exclusive stack loans. Interleaving at any instruction boundary preserves this
separation, since executable and read leases are stable through return. -/
theorem no_concurrent_conflict {a b af bf : State} {left right : List Access}
    (separate : SeparateInvocations a b) (first : VerifiedRun a af left) (second : VerifiedRun b bf right) :
    ∀ e ∈ left, ∀ f ∈ right, NoPeerConflict e f ∧ NoPeerConflict f e := by
  intro e eIn f fIn
  exact ⟨safe_pair separate.2 (first.grants e eIn) (second.grants f fIn),
    safe_pair separate.1 (second.grants f fIn) (first.grants e eIn)⟩

end Discv5.IPFits.ARM64
