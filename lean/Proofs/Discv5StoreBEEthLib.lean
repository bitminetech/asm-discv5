import Reference.Discv5StoreBE

namespace Discv5.StoreBE

open EthLib.Base

private theorem storeBE_div {word : BitVec 64} (i : Nat) :
    byteAt (BitVec.ofNat 64 (word.toNat / 256)) i =
      byteAt word (i+1) := by
  have small : word.toNat / 256 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) word.isLt
  unfold byteAt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

private theorem storeBE_snoc (word : BitVec 64) (n : Nat) :
    encode word (n + 1) =
      encode (BitVec.ofNat 64 (word.toNat / 256)) n ++ [BitVec.ofNat 8 word.toNat] := by
  induction n with
  | zero => simp [encode, byteAt]
  | succ n ih =>
    simp only [encode, List.cons_append, List.cons.injEq]
    exact ⟨(storeBE_div n).symm, ih⟩

private theorem toBE_go_eq (n : Nat) (word : BitVec 64) (written : List UInt8) :
    (ByteOrder.toBE.go n word.toNat written).map UInt8.toBitVec =
      encode word n ++ written.map UInt8.toBitVec := by
  induction n generalizing word written with
  | zero => rfl
  | succ n ih =>
    have small : word.toNat / 256 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) word.isLt
    have tail := ih (BitVec.ofNat 64 (word.toNat / 256)) (UInt8.ofNat word.toNat :: written)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at tail
    rw [ByteOrder.toBE.go, tail, storeBE_snoc, List.append_assoc]
    rfl

theorem ethlibEncode_eq_encode (word : BitVec 64) (n : Nat) :
    ethlibEncode word n = encode word n := by
  change (ByteOrder.toBE.go n word.toNat []).map UInt8.toBitVec = _
  simpa only [List.map_nil, List.append_nil] using toBE_go_eq n word []

end Discv5.StoreBE
