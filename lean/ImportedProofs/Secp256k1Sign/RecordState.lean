import ImportedProofs.Secp256k1Sign.WrapperInput
import Reference.Discv5ResultRecord
import Models.Discv5RecordBuild

namespace Discv5.RecordBuild

open Discv5.Imported.Secp256k1Sign.Supplier
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset capacity)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Crypto.Secp256k1.Sign (Result)

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
attribute [local irreducible] Crypto.Secp256k1.Sign.reference digest signRecord

/-- Entry keys are arbitrary 32-byte strings. Size rejection precedes scalar
    validation. The signed-size check follows the bounded EthLib signing call. -/
def reference (x : Input) (key : Vector UInt8 32) : Nat × Option ByteArray :=
  if (payload x).length > 233 then (4,none)
  else if h : ofBytesBE key.toList < Fn.modulus then
    report (build x ⟨ofBytesBE key.toList,h⟩)
  else (2,none)

theorem reference_eq (x : Input) (key : Vector UInt8 32) :
    publish x (Crypto.Secp256k1.Sign.reference key (digest x)) = reference x key := by
  unfold reference
  split
  · rename_i large
    rw [publish,if_pos large]
  · rename_i fits
    split
    · exact record_call x key _
    · rename_i bad
      rw [invalid_record_call x key (Nat.le_of_not_gt bad),if_neg fits]

theorem signature_width {r : Result} {sig : ByteArray} (ok : r.output = some sig) :
    sig.size = 64 ∧ r.status = 0 := by
  cases r with
  | invalidKey | noNonce | unrecoverable => cases ok
  | signature a b =>
    cases ok
    exact ⟨by simp [EthLib.Cryptography.Rfc6979.int2octets,ByteArray.size],rfl⟩

theorem size_precedence (x : Input) (valid : x.Valid) (r : Result) (sig : ByteArray)
    (ok : r.output = some sig) :
    publish x r = if (payload x).length ≤ 231 then (0,some (pack (signed x (unpack sig)))) else (4,none) := by
  have size : (unpack sig).length = 64 := by
    rw [unpack,List.length_map,Array.length_toList]
    exact (signature_width ok).1
  have fits := fits_record x valid _ size
  unfold EthLib.Networking.Enr.MAX_RECORD_SIZE at fits
  rw [publish]
  split
  · rename_i large
    rw [if_neg (by omega)]
  · rw [ok]
    simp only [pack_size,fits]

theorem no_signature (x : Input) (r : Result) (ok : r.output = none) :
    publish x r = (if (payload x).length > 233 then 4 else localStatus r, none) ∧
    localStatus r ∈ [2,22,23] := by
  constructor
  · rw [publish,ok]
    split <;> rfl
  · cases r <;> first | decide +kernel | cases ok

/-- Pointer-relative state bytes, including inactive entries, table padding,
    the unused suffix of the old record and all unrelated state fields. -/
def stateByte (before : Nat → BitVec 8) (answer : Option ByteArray) (off : Nat) : BitVec 8 :=
  match answer with
  | none => before off
  | some wire =>
    if localLengthOffset.toNat ≤ off ∧ off < localRecordOffset.toNat then
      BitVec.ofNat 8 (wire.size >>> (8 * (off - localLengthOffset.toNat)))
    else if localRecordOffset.toNat ≤ off ∧ off < localRecordOffset.toNat + wire.size then
      ((wire.data[off - localRecordOffset.toNat]?).getD 0).toBitVec
    else before off

theorem unchanged (x : Input) (key : Vector UInt8 32) (before : Nat → BitVec 8)
    (failed : (reference x key).1 ≠ 0) :
    stateByte before (reference x key).2 = before := by
  rw [← reference_eq] at failed ⊢
  rw [failure_no_write _ _ failed]
  rfl

theorem success (x : Input) (valid : x.Valid) (key : Vector UInt8 32)
    (wire : ByteArray) (ok : (reference x key).2 = some wire) :
    (reference x key).1 = 0 ∧ wire.size ≤ capacity ∧ (payload x).length ≤ 231 ∧
    ∃ (d : Fn) (sig : ByteArray), d.val = ofBytesBE key.toList ∧ signRecord x d = .ok sig ∧
      sig.size = 64 ∧ (x.record sig).encode = .ok wire := by
  unfold reference at ok ⊢
  split at ok
  · cases ok
  · rename_i fits
    rw [if_neg fits]
    split at ok
    · rename_i h
      rw [dif_pos h]
      cases result : build x ⟨ofBytesBE key.toList,h⟩ with
      | error => rw [result] at ok; cases ok
      | ok out =>
        rw [result] at ok
        cases out with
        | none => cases ok
        | some bytes =>
          cases ok
          obtain ⟨sig,hsg,len,enc,bound,short⟩ := built _ valid _ _ result
          exact ⟨rfl,bound,short,_,sig,rfl,hsg,len,enc⟩
    · cases ok

theorem outside (before : Nat → BitVec 8) (wire : ByteArray) (off : Nat)
    (out : off < 184 ∨ 192 + wire.size ≤ off) :
    stateByte before (some wire) off = before off := by
  simp only [stateByte,show localLengthOffset.toNat = 184 from rfl,
    show localRecordOffset.toNat = 192 from rfl]
  split <;> first | omega | split <;> first | rfl | omega

theorem record_length (before : Nat → BitVec 8) (wire : ByteArray) (i : Fin 8) :
    stateByte before (some wire) (184 + i.val) =
      BitVec.ofNat 8 (wire.size >>> (8 * i.val)) := by
  simp only [stateByte,show localLengthOffset.toNat = 184 from rfl,
    show localRecordOffset.toNat = 192 from rfl]
  rw [if_pos (by omega), show 184 + i.val - 184 = i.val by omega]

theorem record_byte (before : Nat → BitVec 8) (wire : ByteArray) (i : Fin wire.size) :
    stateByte before (some wire) (192 + i.val) = wire[i.val].toBitVec := by
  simp only [stateByte,show localLengthOffset.toNat = 184 from rfl,
    show localRecordOffset.toNat = 192 from rfl]
  rw [if_neg (by omega),if_pos (by omega),show 192 + i.val - 192 = i.val by omega,
    Array.getElem?_eq_getElem (show i.val < wire.data.size from i.isLt)]
  rfl

end Discv5.RecordBuild
