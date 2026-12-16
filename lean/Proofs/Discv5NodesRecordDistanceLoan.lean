import Proofs.Discv5NodesRecordEndpoint
import Proofs.Discv5NodesRecordSearch

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Inside)

def decodedId (r : ENRDecode.CheckedRecord) : LogDistance.NodeId :=
  BitVec.ofNat 256 (NodeAdd.bigEndianNat r.nodeId.toArray.toList)

theorem decoded_routed (wire : ByteArray) (r : ENRDecode.CheckedRecord) (size : r.publicKey.size = 33) :
    (OnAddNode.routed wire r size).id = decodedId r := rfl

namespace Layout
variable {l : Layout} (v : l.Valid)
include v

theorem responder_span : Inside (⟨l.request.base,32⟩ : Region) l.request := by
  have valid := (request_bounds v).1.1
  change l.request.base.toNat + 152 ≤ 2^64 at valid
  refine ⟨?_,?_⟩
  · change l.request.base.toNat + 32 ≤ 2^64
    omega
  · intro a hit
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by change 32 ≤ 152; decide) _)⟩

theorem decoded_span : Inside (⟨l.output.base,32⟩ : Region) l.output := by
  have valid := (output_inside v).1
  change l.output.base.toNat + 3208 ≤ 2^64 at valid
  refine ⟨?_,?_⟩
  · change l.output.base.toNat + 32 ≤ 2^64
    omega
  · intro a hit
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by change 32 ≤ 3208; decide) _)⟩

end Layout

/-- Addresses visited up to and including the first matching distance.
    Spare halfwords past the counted list are never part of the trace. -/
def searchReads (l : Layout) (needle : Address) (i : Nat) : List Nat → List Address
  | [] => []
  | x :: xs => distancePtr l i ::
      (if x = needle.toNat then [] else searchReads l needle (i+1) xs)

def distanceReads (l : Layout) (q : Request) (r : ENRDecode.CheckedRecord) :=
  searchReads l (BitVec.ofNat 64 (LogDistance.reference q.responder (decodedId r))) 0 q.distances

theorem DistancesAt.reads {l : Layout} {m : OnAddNode.Bytes} {i : Nat} {xs : List Nat}
    {needle : Address} {tr : List Address} {out : Bool} (data : DistancesAt l m i xs)
    (scan : Scan m needle (BitVec.ofNat 64 xs.length) (distancePtr l i) tr out) :
    tr = searchReads l needle i xs := by
  induction xs generalizing i tr out with
  | nil =>
    change Scan m needle 0 _ tr out at scan
    cases scan with
    | done => rfl
    | hit nz _ => exact False.elim (nz rfl)
    | step nz _ _ => exact False.elim (nz rfl)
  | cons x xs ih =>
    have fit := data.room
    rw [List.length_cons] at fit scan
    have cmp : half m (distancePtr l i) = needle ↔ x = needle.toNat := by
      rw [← data.head]
      exact ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩
    generalize hk : BitVec.ofNat 64 (xs.length+1) = k at scan
    cases scan with
    | done =>
      have z := congrArg BitVec.toNat hk
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
      change _ = 0 at z
      omega
    | hit _ eq => rw [searchReads,if_pos (cmp.mp eq)]
    | step _ ne next =>
      rw [searchReads,if_neg (mt cmp.mpr ne)]
      rw [← hk,BitVec.ofNat_add,show BitVec.ofNat 64 1 = (1 : Address) from rfl,
        BitVec.add_sub_cancel,← distancePtr_succ] at next
      exact congrArg (List.cons _) (ih data.tail next)

structure DistanceScan (l : Layout) (m : OnAddNode.Bytes) (q : Request)
    (r : ENRDecode.CheckedRecord) (word : Address) : Prop where
  value : word = BitVec.ofNat 64 (LogDistance.reference q.responder (decodedId r))
  scan : ∃ tr, tr = distanceReads l q r ∧ Scan m word ((m (l.request.base+136)).zeroExtend 64) (l.request.base+140) tr
      (requested q (decodedId r)) ∧ tr.length ≤ 3 ∧
      ∀ p ∈ tr, Inside (⟨p,2⟩ : Region) l.request ∧ p.toNat % 2 = 0

theorem distance_scan {l : Layout} {m : OnAddNode.Bytes} {q : Request}
    {r : ENRDecode.CheckedRecord} {word : Address} (v : l.Valid) (a : RequestAt l m q)
    (result : word = BitVec.ofNat 64 (LogDistance.reference q.responder (decodedId r))) :
    DistanceScan l m q r word := by
  subst word
  obtain ⟨tr,scan,rest⟩ := a.search (decodedId r) v
  refine ⟨rfl,tr,?_,scan,rest⟩
  have count : (m (l.request.base+136)).zeroExtend 64 = BitVec.ofNat 64 q.distances.length := by
    rw [← a.count,BitVec.ofNat_toNat]
  rw [count] at scan
  exact a.distances.reads scan

end Discv5.NodesRecord
