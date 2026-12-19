import ImportedProofs.Discv5OnHandshake.SignedAt

namespace Discv5.OnHandshake

/-- Projection used at the trusted protocol boundary. Never expose the
    derived session keys in a rejection, acceptance or timing test. -/
inductive Selection where
  | missing
  | unknown (slot : Nat)
  | unverified (slot : Nat) (src : Source)
  | invalidKey (slot : Nat) (src : Source)
  | rejected (slot : Nat) (src : Source)
  | accepted (slot : Nat) (src : Source) (message : ByteArray)

def Decision.selection : Decision → Selection
  | .missing => .missing
  | .unknown n => .unknown n
  | .unverified n src => .unverified n src
  | .invalidKey n src => .invalidKey n src
  | .rejected n src _ => .rejected n src
  | .accepted n src _ clear => .accepted n src clear

variable {i j : Input} {n : Nat} {src : Source}

theorem Visible.after_keys (v : Visible i j) (a : Decoded i) (b : Decoded j)
    (h : Authenticator i n src) :
    (afterKdf i n src (DeriveKeys.reference (derivation i n))).selection =
    (afterKdf j n src (DeriveKeys.reference (derivation j n))).selection := by
  have same := v.verdict _ _ h
  cases dx : DeriveKeys.reference (derivation i n) <;>
    cases dy : DeriveKeys.reference (derivation j n) <;>
    simp only [dx,dy,DeriveKeys.status,Option.isSome,reduceCtorEq,↓reduceIte] at same
  · rfl
  · rename_i x y
    have tag := v.tag _ _ _ _ h dx dy
    by_cases ok : authenticated i x
    · simp only [afterKdf,opened a ok,opened b (tag.mp ok),Decision.selection,v.message _ _ _ _ h dx dy ok]
    · rw [afterKdf,afterKdf,rejected a ok,rejected b (mt tag.mpr ok)]
      rfl

theorem Visible.selection (v : Visible i j) (a : Decoded i) (b : Decoded j) :
    (reference i).selection = (reference j).selection := by
  unfold reference
  rw [← v.selected,← v.resolve_eq a b]
  cases found : (probe i).selected with
  | none => rfl
  | some k =>
    cases res : resolve i with
    | none => rfl
    | some peer =>
      have h : Reached i k peer := ⟨found,res⟩
      dsimp only
      unfold OnHandshake.verify
      rw [← v.verification a b h]
      cases sig : IDVerify.reference (identity i k peer) with
      | invalidKey => rfl
      | checked ok =>
        cases ok
        · rfl
        · exact v.after_keys a b ⟨h,sig⟩

end Discv5.OnHandshake
