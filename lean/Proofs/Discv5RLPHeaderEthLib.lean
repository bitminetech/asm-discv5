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

private theorem storeBE_div {word : BitVec 64} (i : Nat) :
    Discv5.StoreBE.byteAt (BitVec.ofNat 64 (word.toNat / 256)) i =
      Discv5.StoreBE.byteAt word (i+1) := by
  have small : word.toNat / 256 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) word.isLt
  unfold Discv5.StoreBE.byteAt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

private theorem storeBE_snoc (word : BitVec 64) (n : Nat) :
    Discv5.StoreBE.encode word (n + 1) =
      Discv5.StoreBE.encode (BitVec.ofNat 64 (word.toNat / 256)) n ++ [BitVec.ofNat 8 word.toNat] := by
  induction n with
  | zero => simp [Discv5.StoreBE.encode, Discv5.StoreBE.byteAt]
  | succ n ih =>
    simp only [Discv5.StoreBE.encode, List.cons_append, List.cons.injEq]
    exact ⟨(storeBE_div n).symm, ih⟩

private theorem toBE_go_eq (n : Nat) (word : BitVec 64) (written : List UInt8) :
    (ByteOrder.toBE.go n word.toNat written).map UInt8.toBitVec =
      Discv5.StoreBE.encode word n ++ written.map UInt8.toBitVec := by
  induction n generalizing word written with
  | zero => rfl
  | succ n ih =>
    have small : word.toNat / 256 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) word.isLt
    have tail := ih (BitVec.ofNat 64 (word.toNat / 256)) (UInt8.ofNat word.toNat :: written)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at tail
    rw [ByteOrder.toBE.go, tail, storeBE_snoc, List.append_assoc]
    rfl

theorem storeBE_eq_ethlib (word : BitVec 64) (n : Nat) :
    (ByteOrder.toBE n word.toNat).toList.map UInt8.toBitVec = Discv5.StoreBE.encode word n := by
  change (ByteOrder.toBE.go n word.toNat []).map UInt8.toBitVec = _
  simpa only [List.map_nil, List.append_nil] using toBE_go_eq n word []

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
