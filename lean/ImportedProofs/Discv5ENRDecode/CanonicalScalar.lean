import ImportedProofs.Discv5ENRDecode.CanonicalHead

namespace Discv5.ENRDecode

open EthLib.Serialization.Rlp
open EthLib.Base

private theorem toBE_readReverse (reversed written : List UInt8) :
    ByteOrder.toBE.go reversed.length (ByteOrder.ofBE reversed.reverse) written =
      reversed.reverse ++ written := by
  induction reversed generalizing written with
  | nil => rfl
  | cons last rest ih =>
    have decoded : ByteOrder.ofBE (rest.reverse ++ [last]) =
        256 * ByteOrder.ofBE rest.reverse + last.toNat := by
      simp only [ByteOrder.ofBE_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.reverse_cons, List.length_cons, ByteOrder.toBE.go, decoded]
    have low : last.toNat < 256 := last.toNat_lt
    have quotient : (256 * ByteOrder.ofBE rest.reverse + last.toNat) / 256 =
        ByteOrder.ofBE rest.reverse := by omega
    have digit : UInt8.ofNat (256 * ByteOrder.ofBE rest.reverse + last.toNat) = last := by
      apply UInt8.toNat_inj.mp
      change (256 * ByteOrder.ofBE rest.reverse + last.toNat) % 256 = last.toNat
      omega
    rw [quotient, digit, ih, List.append_assoc]
    rfl

private theorem toBE_read (bytes : List UInt8) :
    (ByteOrder.toBE bytes.length (ByteOrder.ofBE bytes)).toArray.toList = bytes := by
  have h := toBE_readReverse bytes.reverse []
  simpa only [ByteOrder.toBE, List.toList_toArray, List.length_reverse, List.reverse_reverse,
    List.append_nil] using h

private theorem canonicalByteLength {bytes : List UInt8} (leading : bytes.head? ≠ some 0) :
    ByteOrder.byteLength (ByteOrder.ofBE bytes) = bytes.length := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
    have positive : 0 < first.toNat := by
      by_cases zero : first.toNat = 0
      · exact (leading (congrArg some (UInt8.toNat_inj.mp zero))).elim
      · omega
    let n := ByteOrder.ofBE (first :: rest)
    have upper := ByteOrder.ofBE_lt (first :: rest)
    change n < 256 ^ (rest.length + 1) at upper
    have value : n = 256 ^ rest.length * first.toNat + ByteOrder.ofBE rest := by
      unfold n
      rw [ByteOrder.ofBE_eq_foldl, List.foldl_cons, Nat.mul_zero, Nat.zero_add, ByteOrder.foldl_ofBE]
    have scale : 256 ^ rest.length ≤ n := by
      rw [value]
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ positive) (Nat.le_add_right _ _)
    have nonzero : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) scale)
    have lowerBits : 8 * rest.length ≤ n.log2 := by
      apply (Nat.le_log2 nonzero).2
      simpa only [Nat.pow_mul, show 2^8 = 256 by decide] using scale
    have upperBits : n.log2 < 8 * (rest.length + 1) := by
      apply (Nat.log2_lt nonzero).2
      simpa only [Nat.pow_mul, show 2^8 = 256 by decide] using upper
    change ByteOrder.byteLength n = rest.length + 1
    rw [ByteOrder.byteLength, if_neg nonzero]
    omega

theorem bigEndian_readCanonical (bytes : ByteArray) (canonical : bytes.data.toList.head? ≠ some 0) :
    bigEndian (ByteOrder.ofBE bytes.data.toList) = bytes := by
  apply ByteArray.ext
  apply (Array.toList_inj).1
  change (ByteOrder.toBE _ _).toArray.toList = _
  rw [canonicalByteLength canonical]
  exact toBE_read bytes.data.toList

theorem scalarDecodedCanonical {item : Item} {n : Nat} (decoded : item.toScalar = .ok n) :
    Item.scalar n = item := by
  cases item with
  | list _ => contradiction
  | bytes data =>
    change (if data.data.toList.head? = some (0 : UInt8) then
      Except.error RlpError.leadingZeroInScalar else Except.ok (ByteOrder.ofBE data.data.toList)) =
        .ok n at decoded
    split at decoded
    · contradiction
    next leading =>
      cases decoded
      exact congrArg Item.bytes (bigEndian_readCanonical data leading)

theorem uint64CodecInverse {item : Item} {value : UInt64}
    (decoded : (Codec.ofItem item : Except RlpError UInt64) = .ok value) :
    Codec.toItem value = item := by
  change (do return UInt64.ofNat (← item.toScalarBelow 64)) = .ok value at decoded
  unfold Item.toScalarBelow at decoded
  cases scalarRead : item.toScalar with
  | error error => simp [scalarRead, bind, Except.bind] at decoded
  | ok n =>
    simp only [scalarRead, bind, Except.bind] at decoded
    by_cases fit : n < 2 ^ 64
    · rw [if_pos fit] at decoded
      change Except.ok (ε := RlpError) (UInt64.ofNat n) = .ok value at decoded
      cases decoded
      change Item.scalar (n % (2^64)) = item
      rw [Nat.mod_eq_of_lt fit]
      exact scalarDecodedCanonical scalarRead
    · rw [if_neg fit] at decoded
      contradiction



theorem canonicalScalarFits {bytes : List UInt8} (canonical : bytes.head? ≠ some 0) (width : Nat) :
    ByteOrder.ofBE bytes < 2 ^ (8 * width) ↔ bytes.length ≤ width := by
  rw [← canonicalByteLength canonical, ByteOrder.byteLength]
  split
  · next zero =>
    rw [zero]
    exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.pow_pos (by decide)⟩
  · next nonzero =>
    rw [← Nat.log2_lt nonzero]
    omega

theorem uint64DecodedBytes {item : Item} {value : UInt64}
    (decoded : (Codec.ofItem item : Except RlpError UInt64) = .ok value) :
    ∃ bytes : ByteArray, item = .bytes bytes ∧ bytes.size ≤ 8 ∧ bytes.data.toList.head? ≠ some 0 := by
  change (do return UInt64.ofNat (← item.toScalarBelow 64)) = .ok value at decoded
  cases item with
  | list _ => contradiction
  | bytes bytes =>
    by_cases canonical : bytes.data.toList.head? = some (0 : UInt8)
    · simp [Item.toScalarBelow, Item.toScalar, canonical, bind, Except.bind] at decoded
    · have fit : ByteOrder.ofBE bytes.data.toList < 2 ^ 64 := by
        by_cases fit : ByteOrder.ofBE bytes.data.toList < 2 ^ 64
        · exact fit
        ·
          simp [Item.toScalarBelow, Item.toScalar, canonical, bind, Except.bind, fit] at decoded
      have length := canonicalByteLength canonical
      rw [Array.length_toList] at length
      change _ = bytes.size at length
      refine ⟨bytes, rfl, ?_, canonical⟩
      rw [← length, ByteOrder.byteLength]
      split
      · decide
      next nonzero =>
        have log := (Nat.log2_lt nonzero).mpr fit
        omega

end Discv5.ENRDecode
