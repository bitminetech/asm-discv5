import Reference.Discv5RLPUIntEthLib
import Proofs.Discv5RLPUInt
import Proofs.Discv5RLPHeaderEthLib

namespace Discv5.RLPUInt

open EthLib.Base EthLib.Serialization
open Discv5.RLPHeader (readEthLib lengthBytes_eq_ethlib storeBE_eq_ethlib)

private theorem bigEndian_size (n : Nat) : (Rlp.bigEndian n).size = ByteOrder.byteLength n := by
  change (ByteOrder.toBE _ _).toArray.size = _
  exact Vector.size_toArray _

private theorem bigEndian_single {n : Nat} (one : ByteOrder.byteLength n = 1) :
    Rlp.bigEndian n = ⟨#[UInt8.ofNat n]⟩ := by
  unfold Rlp.bigEndian
  rw [one]
  rfl

private theorem byteLength_one {n : Nat} (nonzero : n ≠ 0) (small : n < 256) :
    ByteOrder.byteLength n = 1 := by
  have bits : n.log2 < 8 := (Nat.log2_lt nonzero).mpr small
  rw [ByteOrder.byteLength, if_neg nonzero]
  omega

private theorem lt_base_of_one {n : Nat} (one : ByteOrder.byteLength n = 1) : n < 256 := by
  have nonzero : n ≠ 0 := by
    intro z
    subst n
    contradiction
  rw [ByteOrder.byteLength, if_neg nonzero] at one
  exact (Nat.log2_lt nonzero).mp (show n.log2 < 8 by omega)

theorem encode_scalar_ethlib (value : BitVec 64) :
    readEthLib (Rlp.encode (.scalar value.toNat)) = .ok (reference value) := by
  by_cases zero : value = 0#64
  · subst value
    rfl
  · have nonzero : value.toNat ≠ 0 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
    by_cases low : value.toNat < 128
    · have small : value.toNat < 256 := by omega
      have data := bigEndian_single (byteLength_one nonzero small)
      have literal : (UInt8.ofNat value.toNat) < 0x80 :=
        UInt8.lt_iff_toNat_lt.mpr (by rw [UInt8.toNat_ofNat_of_lt' small]; exact low)
      unfold Rlp.Item.scalar
      rw [Rlp.encode, data, Rlp.encodeBytes]
      have single : Rlp.isSingleLowByte ⟨#[UInt8.ofNat value.toNat]⟩ = true := by
        change decide (UInt8.ofNat value.toNat < 0x80) = true
        exact decide_eq_true literal
      rw [if_pos single]
      simp only [reference, prefixByte, payload, if_neg zero, if_pos low]
      rfl
    · let data := Rlp.bigEndian value.toNat
      have size : data.size = lengthBytes value :=
        (bigEndian_size value.toNat).trans (lengthBytes_eq_ethlib value).symm
      have bytes : data.data.toList.map UInt8.toBitVec =
          Discv5.StoreBE.encode value (lengthBytes value) := by
        exact (storeBE_eq_ethlib value _).trans (congrArg (Discv5.StoreBE.encode value)
          (lengthBytes_eq_ethlib value).symm)
      have short : data.size < 56 := by
        rw [size]
        have := lengthBytes_bound value
        omega
      have literal : Rlp.isSingleLowByte data = false := by
        by_cases one : ByteOrder.byteLength value.toNat = 1
        · have small := lt_base_of_one one
          have enough : ¬UInt8.ofNat value.toNat < 0x80 := fun h => low (by
            have h' := UInt8.lt_iff_toNat_lt.mp h
            rw [UInt8.toNat_ofNat_of_lt' small] at h'
            exact h')
          unfold data
          rw [bigEndian_single one]
          change decide (UInt8.ofNat value.toNat < 0x80) = false
          exact decide_eq_false enough
        · unfold Rlp.isSingleLowByte
          exact dif_neg (by simpa only [data, bigEndian_size] using one)
      change readEthLib (Rlp.encode (.bytes data)) = _
      rw [Rlp.encode, Rlp.encodeBytes, if_neg (by rw [literal]; decide), Rlp.lengthPrefix, if_pos short]
      change Except.ok (ε := Rlp.RlpError)
        ((UInt8.ofNat (128 + data.size)).toBitVec :: data.data.toList.map UInt8.toBitVec) = _
      rw [size, bytes]
      simp only [reference, prefixByte, payload, if_neg zero, if_neg low]
      rfl

theorem ethlibReference_eq (value : BitVec 64) : ethlibReference value = reference value := by
  unfold ethlibReference
  rw [encode_scalar_ethlib]
  rfl

end Discv5.RLPUInt
