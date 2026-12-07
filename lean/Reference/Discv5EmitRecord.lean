import EthLib.Networking.Enr.Record
import Reference.Discv5Action

namespace Discv5.EmitRecord

open EthLib.Networking.Enr

def kind : BitVec 64 := 5
def lengthOffset : Nat := 16
def dataOffset : Nat := 24

def length (n : Nat) : Nat := ((dataOffset + n + 7) / 8) * 8

structure Record where
  reservation : Action.Reservation
  encoding : ByteArray

/-- The action buffer has an eight-byte length followed by the encoded ENR.
Only complete encodings can be published. Reservation zeroes the padding. -/
def reference (capacity used : Nat) (record : Enr) : Option Record :=
  match record.encode with
  | .error _ => none
  | .ok bytes => (Action.reference capacity used (length bytes.size) kind).map fun r => ⟨r, bytes⟩

theorem reference_encoded (capacity used : Nat) {record : Enr} {bytes : ByteArray}
    (encoded : record.encode = .ok bytes) : reference capacity used record =
      (Action.reference capacity used (length bytes.size) kind).map (fun r => ⟨r, bytes⟩) := by
  unfold reference
  rw [encoded]


end Discv5.EmitRecord
