import ImportedProofs.Secp256k1Sign.SupplierResult
import ImportedProofs.Secp256k1Sign.Changes

namespace Discv5.Imported.Secp256k1Sign.Supplier
open Discv5.RecordBuild
open EthLibIdentity.Cryptography.Secp256k1
open Crypto.Secp256k1.Sign (Result)
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- The result of the two size checks and the intervening signing call.
    The second component is the only permitted record write. -/
def publish (x : Input) (r : Result) : Nat × Option ByteArray :=
  if (payload x).length > 233 then (4,none)
  else match r.output with
    | none => (localStatus r,none)
    | some sig =>
      let wire := pack (signed x (unpack sig))
      if wire.size ≤ 300 then (0,some wire) else (4,none)

def report : Except Secp256k1Error (Option ByteArray) → Nat × Option ByteArray
  | .error e => (status (.error e),none)
  | .ok none => (4,none)
  | .ok (some wire) => (0,some wire)

theorem publish_eq (x : Input) (d : Fn) (r : Result)
    (matchSign : Agrees r (signRecord x d)) :
    publish x r = report (build x d) := by
  obtain ⟨ret,bytes⟩ := matchSign
  unfold publish build
  split
  · rfl
  · rw [bytes,ret]
    cases signRecord x d with
    | error => rfl
    | ok sig =>
      simp only [Except.toOption,bind,Except.bind,pure,Except.pure,EthLib.Networking.Enr.MAX_RECORD_SIZE]
      split <;> rfl

theorem record_call (x : Input) (key : Vector UInt8 32)
    (h : ofBytesBE key.toList < Fn.modulus) :
    publish x (Crypto.Secp256k1.Sign.reference key (digest x)) =
      report (build x ⟨ofBytesBE key.toList,h⟩) :=
  publish_eq _ _ _ (record x key h)

theorem invalid_record_call (x : Input) (key : Vector UInt8 32)
    (bad : Fn.modulus ≤ ofBytesBE key.toList) :
    publish x (Crypto.Secp256k1.Sign.reference key (digest x)) =
      (if (payload x).length > 233 then (4,none) else (2,none)) := by
  rw [out_of_range _ _ bad,publish]
  split <;> rfl

theorem failure_no_write (x : Input) (r : Result) (failed : (publish x r).1 ≠ 0) :
    (publish x r).2 = none := by
  unfold publish at failed ⊢
  by_cases large : (payload x).length > 233
  · rw [if_pos large]
  rw [if_neg large] at failed ⊢
  cases sig : r.output with
  | none => rfl
  | some bytes =>
    rw [sig] at failed
    dsimp only at failed ⊢
    by_cases fit : (pack (signed x (unpack bytes))).size ≤ 300
    · rw [if_pos fit] at failed
      exact False.elim (failed rfl)
    · rw [if_neg fit]

theorem published_wire (x : Input) (ok : x.Valid) (d : Fn) (r : Result)
    (matchSign : Agrees r (signRecord x d)) (wire : ByteArray)
    (out : (publish x r).2 = some wire) :
    (publish x r).1 = 0 ∧ wire.size ≤ 300 ∧
    ∃ sig, r.output = some sig ∧ sig.size = 64 ∧ (x.record sig).encode = .ok wire := by
  rw [publish_eq x d r matchSign] at out ⊢
  cases h : build x d with
  | error => rw [h] at out; cases out
  | ok bytes =>
    rw [h] at out
    cases bytes with
    | none => cases out
    | some data =>
      cases out
      obtain ⟨sig,signed,len,encoded,bound,_⟩ := built x ok d _ h
      exact ⟨rfl,bound,sig,matchSign.2.trans (by rw [signed];rfl),len,encoded⟩

end Discv5.Imported.Secp256k1Sign.Supplier
