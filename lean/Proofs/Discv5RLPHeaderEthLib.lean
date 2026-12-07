import Proofs.Discv5StoreBEEthLib
import Reference.Discv5RLPHeaderEthLib
import Proofs.Discv5LogDistance
import Reference.Discv5RLPHeader

namespace Discv5.RLPHeader

open EthLib.Base
open EthLib.Serialization

private theorem scan_top {w : Nat} (word : BitVec w) (top : Nat)
    (set : word.getLsbD top = true)
    (above : ∀ i, top < i → word.getLsbD i = false)
    (k : Nat) (fit : top < k) :
    Discv5.LogDistance.bitLengthUpTo word k = top + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Discv5.LogDistance.bitLengthUpTo]
    by_cases exactTop : k = top
    · subst k
      rw [set, if_pos rfl]
    · rw [above k (by omega), if_neg (by decide)]
      exact ih (by omega)

theorem bitLength_log2 {w : Nat} (word : BitVec w) :
    Discv5.LogDistance.bitLength word = if word.toNat = 0 then 0 else word.toNat.log2 + 1 := by
  split
  next zero =>
    apply (Discv5.LogDistance.bitLength_zero_iff word).mpr
    exact BitVec.eq_of_toNat_eq zero
  next nonzero =>
    have fit := (Nat.log2_lt nonzero).mpr word.isLt
    change Discv5.LogDistance.bitLengthUpTo word w = _
    apply scan_top _ _ (Nat.testBit_log2 nonzero) _ w fit
    intro i high
    change word.toNat.testBit i = false
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem lengthBytes_eq_ethlib (length : BitVec 64) :
    lengthBytes length = ByteOrder.byteLength length.toNat := by
  unfold lengthBytes ByteOrder.byteLength
  rw [bitLength_log2]
  split <;> omega

theorem storeBE_eq_ethlib (word : BitVec 64) (n : Nat) :
    (ByteOrder.toBE n word.toNat).toList.map UInt8.toBitVec = Discv5.StoreBE.encode word n :=
  Discv5.StoreBE.ethlibEncode_eq_encode word n

theorem lengthPrefix_ethlib (kind : Rlp.PayloadKind) (length : BitVec 64) :
    readEthLib (Rlp.lengthPrefix kind length.toNat) =
      .ok (reference length (BitVec.ofNat 64 kind.offset)) := by
  have fits : length.toNat < 2^64 := length.isLt
  have tag : (BitVec.ofNat 64 kind.offset).toNat = kind.offset := by cases kind <;> decide
  by_cases short : length.toNat ≤ 55
  · have lt : length.toNat < 56 := by omega
    simp only [Rlp.lengthPrefix, if_pos lt, readEthLib, Except.map, reference, prefixByte, payload, if_pos short,
      tag, List.map_cons, List.map_nil]
    rfl
  · have ge : ¬length.toNat < 56 := by omega
    have size : (Rlp.bigEndian length.toNat).size = ByteOrder.byteLength length.toNat := by
      change (ByteOrder.toBE _ _).toArray.size = _
      exact Vector.size_toArray _
    have data : (Rlp.bigEndian length.toNat).data.toList.map UInt8.toBitVec =
        Discv5.StoreBE.encode length (lengthBytes length) := by
      rw [lengthBytes_eq_ethlib]
      exact storeBE_eq_ethlib length _
    simp only [Rlp.lengthPrefix, if_neg ge, if_pos fits, readEthLib, Except.map, reference, prefixByte,
      payload, if_neg short, tag, size, lengthBytes_eq_ethlib]
    change Except.ok (ε := Rlp.RlpError) ((UInt8.ofNat (kind.offset + 55 + ByteOrder.byteLength length.toNat)).toBitVec ::
      (Rlp.bigEndian length.toNat).data.toList.map UInt8.toBitVec) = _
    rw [data, lengthBytes_eq_ethlib]
    rfl

theorem lengthPrefix_ethlib_valid (length tag : BitVec 64) (valid : ValidBase tag) :
    ∃ kind : Rlp.PayloadKind, tag = BitVec.ofNat 64 kind.offset ∧
      readEthLib (Rlp.lengthPrefix kind length.toNat) = .ok (reference length tag) := by
  rcases valid with rfl | rfl
  · exact ⟨.bytes, rfl, lengthPrefix_ethlib .bytes length⟩
  · exact ⟨.list, rfl, lengthPrefix_ethlib .list length⟩

theorem ethlibReference_eq (length tag : BitVec 64) (valid : ValidBase tag) :
    ethlibReference length tag = reference length tag := by
  rcases valid with rfl | rfl
  · change (readEthLib (Rlp.lengthPrefix .bytes length.toNat)).toOption.getD [] = _
    rw [lengthPrefix_ethlib .bytes length]
    rfl
  · change (readEthLib (Rlp.lengthPrefix .list length.toNat)).toOption.getD [] = _
    rw [lengthPrefix_ethlib .list length]
    rfl

end Discv5.RLPHeader
