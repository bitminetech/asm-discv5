import EthLib.Cryptography.Proofs.Hash.Sha256

namespace Discv5.Random.Reference

abbrev Key := Fin 32 → BitVec 8
abbrev Counter := BitVec 64

/-- Bytes of the u64 counter in the order consumed by SHA-256. -/
def littleEndian (counter : Counter) : List (BitVec 8) :=
  List.ofFn fun i : Fin 8 => counter.extractLsb' (8 * i.val) 8

def message (key : Key) (counter : Counter) : ByteArray :=
  ⟨((List.ofFn key ++ littleEndian counter).map UInt8.ofBitVec).toArray⟩

def block (key : Key) (counter : Counter) :=
  EthLib.Cryptography.Hash.Sha256.Spec.hash (message key counter)

def blockCount (size : Nat) : Nat :=
  (size + 31) / 32

def finalCounter (start : Counter) (size : Nat) : Counter :=
  start + BitVec.ofNat 64 (blockCount size)

/-- Index into the SHA-256 stream. The caller only writes indices below its
    granted extent. The final block may contribute fewer than 32 bytes. -/
def outputByte (key : Key) (start : Counter) (index : Nat) : UInt8 :=
  (block key (start + BitVec.ofNat 64 (index / 32))).get! (index % 32)

theorem blockCount_zero : blockCount 0 = 0 := rfl

theorem chunk_decreases (size : Nat) (positive : 0 < size) :
    size - min size 32 < size := by
  omega

theorem blockCount_step (size : Nat) (positive : 0 < size) :
    blockCount size = 1 + blockCount (size - min size 32) := by
  unfold blockCount
  omega

theorem finalCounter_step (start : Counter) (size : Nat) (positive : 0 < size) :
    finalCounter start size = finalCounter (start + 1) (size - min size 32) := by
  unfold finalCounter
  rw [blockCount_step size positive, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

theorem outputByte_first (key : Key) (start : Counter) (index : Nat) (within : index < 32) :
    outputByte key start index = (block key start).get! index := by
  simp [outputByte, Nat.div_eq_of_lt within, Nat.mod_eq_of_lt within]

theorem outputByte_tail (key : Key) (start : Counter) (index : Nat) :
    outputByte key start (32 + index) = outputByte key (start + 1) index := by
  have quotient : (32 + index) / 32 = 1 + index / 32 := by omega
  have remainder : (32 + index) % 32 = index % 32 := by omega
  rw [outputByte, quotient, remainder, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

end Discv5.Random.Reference
