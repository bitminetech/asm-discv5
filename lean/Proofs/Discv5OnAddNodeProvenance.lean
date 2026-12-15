import Proofs.Discv5OnAddNodeRouting
import Proofs.Discv5OnAddNodeBytes

namespace Discv5.OnAddNode

open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl)
open Discv5.NodeAdd (idBytes bigEndianNat secp256k1Prime pointX pointY)
open Discv5.ENRDecode (CheckedRecord)
open EthLib.Cryptography.Hash.Keccak (keccak256)

theorem bigEndian_eq (bytes : List UInt8) : bigEndianNat bytes = ofBE bytes := by
  rw [ofBE_eq_foldl, bigEndianNat]
  simp only [Nat.mul_comm 256]

/-- Coordinate and parity facts exposed by the verified decompressor. -/
def PointLaw (decompress : Decompress) : Prop :=
  ∀ key bytes, decompress key = some bytes →
    let tag := (key.headD 0).toNat
    let x := ofBE key.tail
    ∃ y < secp256k1Prime, (tag = 2 ∨ tag = 3) ∧ x < secp256k1Prime ∧
      y % 2 = tag % 2 ∧ y*y % secp256k1Prime = (x*x*x+7) % secp256k1Prime ∧
      bytes = digits 32 x ++ digits 32 y

private theorem byte_at (xs : Array UInt8) (i : Nat) (fit : i < xs.size) :
    xs[i]! = xs.toList[i]! := by
  rw [getElem!_pos xs i fit, getElem!_pos xs.toList i (by simpa using fit)]
  simp

private theorem key_tag (tag : UInt8) (y : Nat)
    (valid : tag.toNat = 2 ∨ tag.toNat = 3) (parity : y % 2 = tag.toNat % 2) :
    tag = (if y % 2 = 0 then 2 else 3) := by
  split <;> apply UInt8.toNat_inj.mp <;> simp <;> omega

private theorem point_witness {decompress : Decompress} (law : PointLaw decompress)
    {key : ByteArray} (size : key.size = 33) {bytes : List UInt8}
    (point : decompress key.data.toList = some bytes) :
    ∃ p : Vector UInt8 64, p.toArray = bytes.toArray ∧
      pointX p < secp256k1Prime ∧ pointY p < secp256k1Prime ∧
      pointY p * pointY p % secp256k1Prime =
        (pointX p * pointX p * pointX p + 7) % secp256k1Prime ∧
      key.data[0]! = (if pointY p % 2 = 0 then 2 else 3) ∧
      ∀ i < 32, key.data[i+1]! = p.toArray[i]! := by
  have ks : key.data.size = 33 := size
  obtain ⟨y, ylt, valid, xlt, parity, curve, serial⟩ := law _ _ point
  have len : key.data.toList.length = 33 := by simp [ks]
  cases hk : key.data.toList with
  | nil => simp [hk] at len
  | cons tag xs =>
    rw [hk] at len valid xlt parity curve serial
    have width : xs.length = 32 := by simpa using len
    have restored := digits_ofBE xs
    rw [width] at restored
    change bytes = digits 32 (ofBE xs) ++ digits 32 y at serial
    rw [restored] at serial
    subst bytes
    let p : Vector UInt8 64 := ⟨(xs ++ digits 32 y).toArray, by simp [width, digits]⟩
    have xp : pointX p = ofBE xs := by
      rw [pointX, bigEndian_eq]
      simp only [p]
      rw [List.take_left' width]
    have yp : pointY p = y := by
      rw [pointY, bigEndian_eq]
      simp only [p]
      rw [List.drop_left' width]
      exact ofBE_digits (Nat.lt_trans ylt (by decide))
    refine ⟨p, rfl, xp.symm ▸ xlt, yp.symm ▸ ylt, ?_, ?_, ?_⟩
    · rw [xp, yp]
      exact curve
    · rw [yp, byte_at _ _ (by omega), hk]
      exact key_tag tag y valid parity
    · intro i hi
      rw [byte_at _ _ (by omega), hk, byte_at p.toArray i (by simp; omega)]
      simp only [p]
      rw [getElem!_pos _ _ (by simp [width]; omega), getElem!_pos _ _ (by simp [width]; omega),
        List.getElem_cons_succ, List.getElem_append_left (by omega)]

theorem provenance {decompress : Decompress} {verify : Verify} {wire : ByteArray} {r : CheckedRecord}
    (law : PointLaw decompress) (accepted : selected decompress verify wire = some r)
    (size : r.publicKey.size = 33) : NodeAdd.CheckedProvenance (routed wire r size) := by
  obtain ⟨_, parsed, checked⟩ := selection.mp accepted
  have auth := authentication checked
  obtain ⟨bytes, decompressed, digest⟩ := auth.point
  obtain ⟨p, repr, xlt, ylt, curve, parity, key⟩ := point_witness law size decompressed
  refine ⟨?_, auth.scheme, auth.key, p, xlt, ylt, curve, parity, key, ?_⟩
  · simpa only [routed, Array.toArray_toList] using parsed
  · intro i hi
    change idBytes (BitVec.ofNat 256 (bigEndianNat r.nodeId.toArray.toList)) i = _
    rw [repr, ← digest, idBytes, bigEndian_eq, word_byte _ (by simp) _ hi,
      ← byte_at _ i (by simpa using hi)]

end Discv5.OnAddNode
