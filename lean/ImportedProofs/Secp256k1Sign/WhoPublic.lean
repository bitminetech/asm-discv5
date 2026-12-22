import ImportedProofs.Secp256k1Sign.WhoFind

namespace Discv5.OnWhoareyou

open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 30000
set_option maxHeartbeats 2300000
attribute [local irreducible] find slots ephemeral publicKey DeriveKeys.reference IDSign.reference
  PacketEncode.reference older

/-- Observations that can affect control flow in the wrapper. Only callees
actually reached contribute a status. No agreement on the scalar, shared
secret, signature bytes, nonce or generator state is needed here. -/
structure ControlPublic (a b : Input) : Prop extends SearchPublic a b where
  drawn : ∀ j, waiting a = some j →
    (publicKey (ephemeral a)).isSome = (publicKey (ephemeral b)).isSome
  derived : ∀ j, waiting a = some j → (publicKey (ephemeral a)).isSome = true →
    (DeriveKeys.reference (derivation a j)).isSome = (DeriveKeys.reference (derivation b j)).isSome
  signed : ∀ j, waiting a = some j → ∀ u v, publicKey (ephemeral a) = some u →
    publicKey (ephemeral b) = some v → (DeriveKeys.reference (derivation a j)).isSome = true →
    (IDSign.reference (signing a u)).isOk = (IDSign.reference (signing b v)).isOk
  packet : ∀ j, waiting a = some j → ∀ u v, publicKey (ephemeral a) = some u →
    publicKey (ephemeral b) = some v → ∀ k l, DeriveKeys.reference (derivation a j) = some k →
    DeriveKeys.reference (derivation b j) = some l → ∀ x y, IDSign.reference (signing a u) = .ok x →
    IDSign.reference (signing b v) = .ok y →
    older a = older b ∧ (PacketEncode.reference (packet a j u k x)).isOk =
      (PacketEncode.reference (packet b j v l y)).isOk

theorem SearchPublic.refl (a : Input) : SearchPublic a a :=
  ⟨rfl,rfl,fun _ _ => rfl,rfl,fun _ _ => Iff.rfl⟩

theorem ControlPublic.refl (a : Input) : ControlPublic a a := by
  refine ⟨SearchPublic.refl a,fun _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩
  · intro _ _ u v x y _
    cases Option.some.inj (x.symm.trans y)
    rfl
  · intro _ _ u v x y k l ek el p q ep eq
    cases Option.some.inj (x.symm.trans y)
    cases Option.some.inj (ek.symm.trans el)
    cases Except.ok.inj (ep.symm.trans eq)
    exact ⟨rfl,rfl⟩

variable {a b : Input} {j : Nat}

theorem ControlPublic.active (h : ControlPublic a b) (wa : waiting a = some j) :
    route a = route b := by
  have wb := h.toSearchPublic.waiting_eq.symm.trans wa
  have drawn := h.drawn j wa
  cases ka : publicKey (ephemeral a) with
  | none =>
    have kb : publicKey (ephemeral b) = none := by
      cases k : publicKey (ephemeral b) <;> first | rfl | simp [ka,k] at drawn
    rw [(route_key wa ka).1,(route_key wb kb).1]
  | some u =>
    obtain ⟨v,kb⟩ : ∃ v, publicKey (ephemeral b) = some v := by
      cases k : publicKey (ephemeral b) with
      | none => simp [ka,k] at drawn
      | some v => exact ⟨v,rfl⟩
    have derived := h.derived j wa (by rw [ka];rfl)
    cases da : DeriveKeys.reference (derivation a j) with
    | none =>
      have db : DeriveKeys.reference (derivation b j) = none := by
        cases d : DeriveKeys.reference (derivation b j) <;> first | rfl | simp [da,d] at derived
      rw [route_derivation wa ka da,route_derivation wb kb db]
    | some k =>
      obtain ⟨l,db⟩ : ∃ l, DeriveKeys.reference (derivation b j) = some l := by
        cases d : DeriveKeys.reference (derivation b j) with
        | none => simp [da,d] at derived
        | some l => exact ⟨l,rfl⟩
      have signed := h.signed j wa u v ka kb (by rw [da];rfl)
      cases sa : IDSign.reference (signing a u) <;> cases sb : IDSign.reference (signing b v)
      · rw [route_signature wa ka da sa,route_signature wb kb db sb]
      · simp [sa,sb,Except.isOk,Except.toBool] at signed
      · simp [sa,sb,Except.isOk,Except.toBool] at signed
      · obtain ⟨old,ok⟩ := h.packet j wa u v ka kb k l da db _ _ sa sb
        rw [route_packet wa ka da sa,route_packet wb kb db sb,old,ok]

theorem ControlPublic.route_eq (h : ControlPublic a b) : route a = route b := by
  cases f : find a with
  | none => rw [(route_miss f).1,(route_miss (h.hit.symm.trans f)).1]
  | some j =>
    by_cases w : (slots a j).marker = 1
    · exact h.active (waiting_iff.mpr ⟨f,w⟩)
    · rw [(route_duplicate f w).1,
        (route_duplicate (h.hit.symm.trans f) (mt (h.pending j f).mpr w)).1]

theorem ControlPublic.schedule (h : ControlPublic a b) :
    path (route a) = path (route b) ∧ calls (route a) = calls (route b) := by
  rw [h.route_eq]
  exact ⟨rfl,rfl⟩

end Discv5.OnWhoareyou
