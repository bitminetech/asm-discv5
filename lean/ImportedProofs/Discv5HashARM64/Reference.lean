import Reference.Keccak256

namespace Discv5.Hash

abbrev Digest := Vector UInt8 32

def capacity : Nat := 304

def stackInput (bytes : ByteArray) : Crypto.Reference.ByteList :=
  { size := 328, offset := 24, bytes := bytes }

def reference (selector : BitVec 64) (bytes : ByteArray) : Nat × Digest :=
  if selector = 0 then Crypto.Reference.sha256 (stackInput bytes)
  else Crypto.Reference.keccak256 (stackInput bytes)

theorem stackInput_wellFormed (bytes : ByteArray) (count : bytes.size ≤ capacity) :
    (stackInput bytes).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 328 ∧ bytes.size ≤ 328 - 24
  exact ⟨by decide, by decide, by decide, count⟩

theorem reference_keccak (selector : BitVec 64) (bytes : ByteArray) (selected : selector ≠ 0) :
    reference selector bytes = (0, EthLib.Cryptography.Hash.Keccak.keccak256 bytes) := by
  simp only [reference, if_neg selected]
  rfl

end Discv5.Hash
