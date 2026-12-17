import Models.Discv5LoadBE

namespace Discv5.LoadBE

theorem reference_foldl (bytes : List UInt8) :
    reference bytes = bytes.foldl (fun acc b => 256 * acc + b.toNat) 0 :=
  EthLib.Base.ByteOrder.ofBE_eq_foldl bytes

theorem reference_lt (bytes : List UInt8) : reference bytes < 256 ^ bytes.length :=
  EthLib.Base.ByteOrder.ofBE_lt bytes

private theorem reference_cons (head : UInt8) (tail : List UInt8) :
    reference (head :: tail) = head.toNat * 256 ^ tail.length + reference tail := by
  change EthLib.Base.ByteOrder.ofBE (head :: tail) =
    head.toNat * 256 ^ tail.length + EthLib.Base.ByteOrder.ofBE tail
  rw [EthLib.Base.ByteOrder.ofBE_eq_foldl, List.foldl_cons, EthLib.Base.ByteOrder.foldl_ofBE]
  simp [Nat.mul_comm]

private theorem appendByte_nat (value : BitVec 64) (byte : UInt8) :
    appendByte value byte = BitVec.ofNat 64 (value.toNat * 256 + byte.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have byteBound : byte.toNat < 256 := byte.toBitVec.isLt
  have shifted :
      (value.toNat <<< 8) % 2 ^ 64 = (value.toNat % 2 ^ 56) <<< 8 := by
    simp only [Nat.shiftLeft_eq]
    change (value.toNat * 256) % (2 ^ 56 * 256) = (value.toNat % 2 ^ 56) * 256
    rw [Nat.mul_mod_mul_right]
  simp only [appendByte, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (value.toNat <<< 8) % 2 ^ 64 ||| byte.toNat % 2 ^ 64 =
    (value.toNat * 256 + byte.toNat) % 2 ^ 64
  rw [shifted, Nat.mod_eq_of_lt (show byte.toNat < 2 ^ 64 by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (show byte.toNat < 2 ^ 8 from byteBound), Nat.shiftLeft_eq]
  have reduced : (value.toNat % 2 ^ 56 * 256 + byte.toNat) < 2 ^ 64 := by
    have residue := Nat.mod_lt value.toNat (by decide : 0 < 2 ^ 56)
    omega
  have shiftedMul : value.toNat * 256 % 2 ^ 64 = value.toNat % 2 ^ 56 * 256 := by simpa [Nat.shiftLeft_eq] using shifted
  rw [Nat.add_mod (value.toNat * 256), shiftedMul,
    Nat.mod_eq_of_lt (show byte.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt reduced]

private theorem accumulate_ofNat (value : Nat) (bytes : List UInt8) :
    accumulate (BitVec.ofNat 64 value) bytes =
      BitVec.ofNat 64 (value * 256 ^ bytes.length + reference bytes) := by
  induction bytes generalizing value with
  | nil => simp [accumulate, reference, EthLib.Base.ByteOrder.ofBE_eq_foldl]
  | cons head tail ih =>
    rw [accumulate, appendByte_nat]
    have normalization :
        BitVec.ofNat 64 ((BitVec.ofNat 64 value).toNat * 256 + head.toNat) =
          BitVec.ofNat 64 (value * 256 + head.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      rw [Nat.add_mod ((value % 2 ^ 64) * 256), Nat.mod_mul_mod, ← Nat.add_mod]
    rw [normalization, ih]
    congr 1
    simp only [reference_cons, List.length_cons, Nat.pow_succ', Nat.add_mul, Nat.mul_assoc]
    omega

/-- The 64-bit loop accumulator equals the positional reference for every legal extent. -/
theorem accumulate_matches_reference (bytes : List UInt8) (extent : bytes.length ≤ 8) :
    (accumulate 0 bytes).toNat = reference bytes := by
  change (accumulate (BitVec.ofNat 64 0) bytes).toNat = _
  rw [accumulate_ofNat]
  simp only [Nat.zero_mul, Nat.zero_add, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have scale : 256 ^ bytes.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) extent) (by decide)
  exact Nat.lt_of_lt_of_le (reference_lt bytes) scale

end Discv5.LoadBE
