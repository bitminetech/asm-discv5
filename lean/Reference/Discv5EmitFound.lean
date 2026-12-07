import EthLib.Networking.Enr.Record
import Reference.Discv5Action

namespace Discv5.EmitFound

open EthLib.Networking.Enr

def kind : BitVec 64 := 2
def idOffset : Nat := 16
def lengthOffset : Nat := 48
def dataOffset : Nat := 56
def length (n : Nat) : Nat := ((dataOffset + n + 7) / 8) * 8

structure Record where
  reservation : Action.Reservation
  nodeId : Nat → BitVec 8
  encoding : ByteArray

def reference (capacity used : Nat) (nodeId : Nat → BitVec 8) (record : Enr) : Option Record :=
  match record.encode with
  | .error _ => none
  | .ok bytes =>
    (Action.reference capacity used (length bytes.size) kind).map fun reservation => ⟨reservation, nodeId, bytes⟩

theorem reference_encoded (capacity used : Nat) (nodeId : Nat → BitVec 8) {record : Enr} {bytes : ByteArray}
    (encoded : record.encode = .ok bytes) : reference capacity used nodeId record =
      (Action.reference capacity used (length bytes.size) kind).map (fun r => ⟨r, nodeId, bytes⟩) := by
  unfold reference
  rw [encoded]

end Discv5.EmitFound
