import ImportedProofs.Secp256k1Sign.WhoScanInput
import ImportedProofs.Secp256k1Sign.WhoSendPublic
import ImportedProofs.Secp256k1Sign.WhoScanPublic
import ImportedProofs.Secp256k1Sign.WhoSign

namespace Discv5.OnWhoareyou

open EthLibIdentity.Networking.Discv5 (SessionKeys)

def PacketReady (i : Input) (j : Fin 32) (keys : SessionKeys) (out : PacketEncode.Output) : Prop :=
  ∃ pt sig, publicKey (ephemeral i) = some pt ∧
    DeriveKeys.reference (derivation i j.val) = some keys ∧
    IDSign.reference (signing i pt) = .ok sig ∧
    PacketEncode.reference (packet i j.val pt keys sig) = .ok out

theorem PacketReady.unique {i : Input} {j : Fin 32} {x y : SessionKeys} {a b : PacketEncode.Output}
    (left : PacketReady i j x a) (right : PacketReady i j y b) : x = y ∧ a = b := by
  obtain ⟨p,s,hp,hx,hs,ha⟩ := left
  obtain ⟨q,t,hq,hy,ht,hb⟩ := right
  cases Option.some.inj (hp.symm.trans hq)
  cases Option.some.inj (hx.symm.trans hy)
  cases Except.ok.inj (hs.symm.trans ht)
  exact ⟨rfl,Except.ok.inj (ha.symm.trans hb)⟩

/-- Cache search and encoding decisions are public only after signing succeeds.
The resend scan is observable only for an encoded packet. -/
structure Public (i k : Input) : Prop extends SigningPublic i k where
  layout : i.layout = k.layout
  send : ∀ j : Fin 32, waiting i = some j.val → ∀ pt keys sig,
    publicKey (ephemeral i) = some pt →
    DeriveKeys.reference (derivation i j.val) = some keys →
    IDSign.reference (signing i pt) = .ok sig → SendPublic i k j.val
  resend : ∀ j : Fin 32, waiting i = some j.val → ∀ x a y b,
    PacketReady i j x a → PacketReady k j y b →
    ResendPublic (forResend i) (forResend k) j (forwarded i x a) (forwarded k y b)

theorem CachePublic.refl (i : Input) : CachePublic i i :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩

theorem SendPublic.refl (i : Input) (j : Nat) : SendPublic i i j :=
  ⟨⟨⟨SearchPublic.refl i,rfl,rfl,fun _ => rfl⟩,CachePublic.refl i,rfl,rfl,fun _ => rfl⟩,rfl,rfl⟩

theorem ResendPublic.refl (i : Input) (j : Fin 32) (x : SendMessage.Input) : ResendPublic i i j x x :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Public.refl (i : Input) : Public i i := by
  refine ⟨⟨⟨ControlPublic.refl i,fun _ _ _ => rfl⟩,?_⟩,rfl,?_,?_⟩
  · intro _ _ u v x y _
    cases Option.some.inj (x.symm.trans y)
    rfl
  · intro j _ _ _ _ _ _ _
    exact SendPublic.refl i j.val
  · intro j _ x a y b left right
    obtain ⟨rfl,rfl⟩ := left.unique right
    exact ResendPublic.refl _ _ _

end Discv5.OnWhoareyou
