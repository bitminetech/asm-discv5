import ImportedProofs.Discv5OnHandshake.Chosen
import ImportedProofs.Discv5OnHandshake.Effects

namespace Discv5.OnHandshake
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {α : Type} {i j : Input} {x y : SessionKeys} {p : Port} {r : Plan α}

/-- A reached decryption or handler call is downstream of a successful
    signature check, including when the packet itself fails authentication. -/
theorem signed_at (seen : Part.child p ∈ r.parts i)
    (stage : p = .openMessage ∨ p = .dispatch) (left : UsesKey i x) :
    ∃ n src, Authenticator i n src ∧ DeriveKeys.reference (derivation i n) = some x := by
  obtain ⟨n,found,derived⟩ := left
  have hit : p ∈ (r.parts i).filterMap Part.port :=
    List.mem_filterMap.mpr ⟨_,seen,rfl⟩
  rw [r.itinerary_eq,itinerary,reference,found] at hit
  have outside : p ∉ resolution i := by
    rcases resolution_cases i with h | h | h <;> rcases stage with rfl | rfl <;> simp [h]
  have prior : p ≠ .probe ∧ p ≠ .verify := by
    rcases stage with rfl | rfl <;> decide
  cases h : resolve i with
  | none => simp [h,prior.1,outside,following] at hit
  | some src =>
    refine ⟨n,src,⟨⟨found,h⟩,?_⟩,derived⟩
    cases z : IDVerify.reference (identity i n src) with
    | invalidKey => simp [h,verify,z,prior.1,prior.2,outside,following] at hit
    | checked ok =>
      cases ok
      · simp [h,verify,z,prior.1,prior.2,outside,following] at hit
      · rfl

theorem Visible.opened_status (v : Visible i j) (a : Decoded i) (b : Decoded j)
    (seen : Part.child .openMessage ∈ r.parts i) (left : UsesKey i x) (right : UsesKey j y) :
    (attempt i x).1 = 0 ↔ (attempt j y).1 = 0 := by
  obtain ⟨n,src,h,dx⟩ := signed_at seen (.inl rfl) left
  obtain ⟨m,found,dy⟩ := right
  cases Option.some.inj (h.found.symm.trans (v.selected.trans found))
  have agree := v.tag _ _ _ _ h dx dy
  by_cases ok : authenticated i x
  · rw [opened a ok,opened b (agree.mp ok)]
  · rw [rejected a ok,rejected b (mt agree.mpr ok)]

theorem Visible.delivered (v : Visible i j)
    (seen : Part.child .dispatch ∈ r.parts i) (left : UsesKey i x) (right : UsesKey j y)
    (ok : authenticated i x) : plaintext i x = plaintext j y := by
  obtain ⟨n,src,h,dx⟩ := signed_at seen (.inr rfl) left
  obtain ⟨m,found,dy⟩ := right
  cases Option.some.inj (h.found.symm.trans (v.selected.trans found))
  exact v.message _ _ _ _ h dx dy ok

end Discv5.OnHandshake
