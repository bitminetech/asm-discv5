import ImportedProofs.Discv5OnHandshake.Visible

namespace Discv5.OnHandshake

open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {α : Type} {i b : Input} {j : Nat} {src : Source} {x y : SessionKeys}
  (r : Plan α)

theorem Visible.decrypt (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (h : Authenticator i j src) (left : DeriveKeys.reference (derivation i j) = some x)
    (right : DeriveKeys.reference (derivation b j) = some y) :
    r.decrypt i j src x = r.decrypt b j src y := by
  have eq := v.tag _ _ _ _ h left right
  unfold Plan.decrypt
  by_cases valid : authenticated i x
  · rw [opened a valid,opened d (eq.mp valid)]
  · rw [rejected a valid,rejected d (mt eq.mpr valid)]

theorem Visible.derive (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (h : Authenticator i j src) : r.derive i j src = r.derive b j src := by
  have same := v.verdict _ _ h
  unfold Plan.derive
  cases left : DeriveKeys.reference (derivation i j) <;>
    cases right : DeriveKeys.reference (derivation b j) <;>
    simp only [left,right,DeriveKeys.status,Option.isSome,reduceCtorEq,↓reduceIte] at same
  · rfl
  · simp only [v.decrypt r a d h left right]

theorem Visible.verify (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (h : Reached i j src) : r.verify i j src = r.verify b j src := by
  unfold Plan.verify
  rw [← v.verification a d h]
  cases sig : IDVerify.reference (identity i j src) with
  | invalidKey => rfl
  | checked ok =>
    cases ok
    · simp only [Bool.false_eq_true,↓reduceIte]
    · simp only [↓reduceIte,v.derive r a d (show Authenticator i j src from ⟨h,sig⟩)]

theorem Visible.table (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (found : (probe i).selected = some j) (empty : i.record.size = 0) :
    r.table i j = r.table b j := by
  unfold Plan.table
  rw [← v.node empty]
  cases peer : lookup i with
  | none => rfl
  | some k =>
    have h : Reached i j (.cached k) := ⟨found, by rw [absent empty,peer]; rfl⟩
    simp only [v.verify r a d h]

theorem Visible.compareId (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (found : (probe i).selected = some j) :
    r.compareId i j = r.compareId b j := by
  unfold Plan.compareId
  rw [← v.resolve_eq a d]
  cases peer : resolve i with
  | none => rfl
  | some s =>
    have h : Reached i j s := ⟨found,peer⟩
    simp only [v.verify r a d h]

theorem Visible.parts (v : Visible i b) (a : Decoded i) (d : Decoded b) :
    r.parts i = r.parts b := by
  unfold Plan.parts
  rw [← v.selected]
  cases found : (probe i).selected with
  | none => rfl
  | some j =>
    by_cases empty : i.record.size = 0
    · simp only [Plan.select,← v.record a d,if_pos empty,v.table r a d found empty]
    · simp only [Plan.select,← v.record a d,if_neg empty,Plan.record,v.compareId r a d found]

end Discv5.OnHandshake
