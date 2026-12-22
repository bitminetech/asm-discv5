import ImportedProofs.Secp256k1Sign.StepCheck

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

/-- Each continuation consumes at least one header. The final visit either
    finds the end of the list or stops on the first malformed event. -/
inductive Traversal {σ : Type} (halt : σ → Nat → Nat → σ → Prop)
    (more : σ → Nat → Nat → Nat → σ → Prop) : σ → Nat → Nat → σ → Nat → Prop where
  | finish {s p n t} (last : halt s p n t) : Traversal halt more s p n t 1
  | next {s p n u k t visits} (step : more s p n k u)
      (rest : Traversal halt more u (p+k) (n-k) t visits) :
      Traversal halt more s p n t (visits+1)

variable {σ : Type} {halt : σ → Nat → Nat → σ → Prop}
  {more : σ → Nat → Nat → Nat → σ → Prop}

theorem Traversal.result (valid : σ → Nat → Nat → Prop) (count : σ → Nat)
    (reject finish : σ → Prop)
    (last : ∀ s p n t, valid s p n → halt s p n t →
      (scan b p n = none ∧ reject t) ∨ (scan b p n = some [] ∧ finish t ∧ count t = count s))
    (step : ∀ s p n k u, valid s p n → more s p n k u →
      16 ≤ k ∧ k ≤ n ∧ valid u (p+k) (n-k) ∧ count u = count s+1 ∧
      scan b p n = (scan b (p+k) (n-k)).map (event b p :: ·))
    {s t : σ} {visits : Nat} (path : Traversal halt more s p n t visits)
    (start : valid s p n) :
    visits ≤ n/16+1 ∧
    match scan b p n with
    | none => reject t
    | some es => finish t ∧ count t = count s + es.length ∧ visits = es.length+1 := by
  induction path with
  | finish endStep =>
    rcases last _ _ _ _ start endStep with ⟨bad,exit⟩ | ⟨done,exit,same⟩
    · rw [bad]
      exact ⟨by omega,exit⟩
    · rw [done]
      exact ⟨by omega,exit,same,rfl⟩
  | next run _ ih =>
    obtain ⟨least,room,invariant,inc,eq⟩ := step _ _ _ _ _ start run
    obtain ⟨bound,out⟩ := ih invariant
    refine ⟨by omega,?_⟩
    rw [eq]
    split at out
    next bad =>
      rw [bad]
      exact out
    next es good =>
      rw [good]
      exact ⟨out.1,by simp only [out.2.1,inc,List.length_cons]; omega,
        by simp only [out.2.2,List.length_cons]⟩

end Discv5.Step
