import Reference.Discv5NodesRecord
import Proofs.Discv5RLPHeaderEthLib
import Proofs.Discv5RLPHeader
import Proofs.Discv5OnAddNodeAdmission

namespace Discv5.NodesRecord

open EthLib.Serialization.Rlp (Item joinEncodings lengthPrefix encode)
open Discv5.OnAddNode (Decompress Verify selected)

def prefixWidth (n : BitVec 64) : Nat :=
  if n.toNat ≤ 55 then 1 else RLPHeader.lengthBytes n + 1

theorem width_bounds (n : BitVec 64) : 0 < prefixWidth n ∧ prefixWidth n ≤ 9 := by
  have bound := RLPHeader.lengthBytes_bound n
  unfold prefixWidth
  split <;> omega

theorem prefix_exact (n : BitVec 64) {header : ByteArray}
    (encoded : lengthPrefix .list n.toNat = .ok header) :
    header.size = prefixWidth n := by
  have h := RLPHeader.lengthPrefix_ethlib .list n
  rw [encoded] at h
  have eq := Except.ok.inj h
  have lengths := congrArg List.length eq
  rw [List.length_map, Array.length_toList, RLPHeader.reference_length] at lengths
  exact lengths

/-- The item descriptor points past the prefix. Both its payload and the
prefix must originate from a valid decoded list in the granted message. -/
structure ListView (items : List Item) (n : BitVec 64) where
  header : ByteArray
  payload : ByteArray
  joined : joinEncodings items = .ok payload
  length : payload.size = n.toNat
  headerEq : lengthPrefix .list n.toNat = .ok header

variable {items : List Item} {n : BitVec 64}

theorem ListView.wire (v : ListView items n) :
    recordWire (.list items) = some (v.header ++ v.payload) := by
  rw [recordWire, encode, v.joined]
  simp only [bind, Except.bind, v.length, v.headerEq, pure, Except.pure, Except.toOption]

theorem ListView.size (v : ListView items n) :
    (v.header ++ v.payload).size = n.toNat + prefixWidth n := by
  rw [ByteArray.size_append, v.length, prefix_exact n v.headerEq, Nat.add_comm]

theorem ListView.from_payload (v : ListView items n) (start : BitVec 64) :
    (start + BitVec.ofNat 64 v.header.size) - BitVec.ofNat 64 (prefixWidth n) = start := by
  rw [prefix_exact n v.headerEq, BitVec.add_sub_cancel]

theorem ListView.count (v : ListView items n) (fit : (v.header ++ v.payload).size < 2^64) :
    (n + BitVec.ofNat 64 (prefixWidth n)).toNat = (v.header ++ v.payload).size := by
  rw [v.size] at fit ⊢
  have bound := (width_bounds n).2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prefixWidth n < 2^64),
    Nat.mod_eq_of_lt fit]

variable (decompress : Decompress) (verify : Verify) (i : Input)

theorem skip_bytes (b : ByteArray) : reference decompress verify i (.bytes b) = ignored i := rfl

theorem skip_long (v : ListView items n) (large : 300 < n.toNat + prefixWidth n) :
    reference decompress verify i (.list items) = ignored i := by
  have over : (v.header ++ v.payload).size > 300 := by rw [v.size]; exact large
  have bad : selected decompress verify (v.header ++ v.payload) = none := if_pos over
  simp [reference, v.wire, bad]

theorem skip_rejected (v : ListView items n)
    (bad : selected decompress verify (v.header ++ v.payload) = none) :
    reference decompress verify i (.list items) = ignored i := by
  simp [reference, v.wire, bad]

end Discv5.NodesRecord
