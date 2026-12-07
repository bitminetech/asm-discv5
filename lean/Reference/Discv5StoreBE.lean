import Init.Data.BitVec
import EthLib.Base.ByteOrder

namespace Discv5.StoreBE

/-- Byte at the given significance, numbered from the least significant byte. -/
def byteAt (value : BitVec 64) (significance : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (value.toNat / 256 ^ significance)

/-- The low `n` bytes of the input, in descending order of significance.
The assembly's callable domain is `n ≤ 8`. -/
def encode (value : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => byteAt value n :: encode value n

@[simp] theorem encode_length (value : BitVec 64) (n : Nat) :
    (encode value n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encode, ih]

theorem encode_get (value : BitVec 64) (n i : Nat) (valid : i < n) :
    (encode value n)[i]'(by simpa using valid) = byteAt value (n - 1 - i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [encode]
    | succ i =>
      have tail : i < n := by omega
      have offset : n - (i + 1) = n - 1 - i := by omega
      simpa [encode, offset] using ih i tail

/-- The EthLib big-endian encoding of the low `n` bytes. -/
def ethlibEncode (value : BitVec 64) (n : Nat) : List (BitVec 8) :=
  (EthLib.Base.ByteOrder.toBE n value.toNat).toList.map UInt8.toBitVec

@[simp] theorem ethlibEncode_length (value : BitVec 64) (n : Nat) :
    (ethlibEncode value n).length = n := by
  simp [ethlibEncode]

end Discv5.StoreBE
