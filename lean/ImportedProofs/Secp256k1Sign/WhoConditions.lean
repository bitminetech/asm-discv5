import ImportedProofs.Secp256k1Sign.WhoDeliveryInput

namespace Discv5.OnWhoareyou

open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.Baseline (Address)
open private status_zero from ImportedProofs.Secp256k1Sign.WhoSign

attribute [local irreducible] IDSign.reference publicKey DeriveKeys.reference

structure Conditions (i : Input) (code : Address → Prop) : Prop where
  valid : i.Valid
  counts : RequestsResend.Counts i.layout i.mem
  space : RequestDispatch.Space i.layout i.send code
  nested : RequestDispatch.Space (forResend i).layout i.send code

variable {i k : Input} {j : Fin 32} {code : Address → Prop}
    {pt qt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}

theorem Conditions.delivery (h : Conditions i code) (wait : waiting i = some j.val)
    (point : publicKey (ephemeral i) = some pt)
    (derived : DeriveKeys.reference (derivation i j.val) = some keys)
    (signed : IDSign.reference (signing i pt) = .ok sig) :
    DeliveryInput i j pt keys sig code :=
  ⟨h.valid,wait,point,derived,signed,h.counts,h.space,h.nested⟩

theorem SigningPublic.outcomes (h : SigningPublic i k) (wait : waiting i = some j.val)
    (first : publicKey (ephemeral i) = some pt) (second : publicKey (ephemeral k) = some qt)
    (derived : DeriveKeys.reference (derivation i j.val) = some keys) :
    (∃ a b, IDSign.reference (signing i pt) = .error a ∧ IDSign.reference (signing k qt) = .error b) ∨
    (∃ a b, IDSign.reference (signing i pt) = .ok a ∧ IDSign.reference (signing k qt) = .ok b) := by
  have same := h.code _ wait _ _ first second (by rw [derived]; rfl)
  have ok : (IDSign.reference (signing i pt)).isOk = true ↔
      (IDSign.reference (signing k qt)).isOk = true := by
    rw [← status_zero,← status_zero,same]
  cases left : IDSign.reference (signing i pt) <;> cases right : IDSign.reference (signing k qt) <;>
    simp [left,right,Except.isOk,Except.toBool] at ok ⊢

end Discv5.OnWhoareyou
