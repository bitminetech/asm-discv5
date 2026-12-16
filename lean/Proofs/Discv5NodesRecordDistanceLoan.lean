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

structure DistanceScan (l : Layout) (m : OnAddNode.Bytes) (q : Request)
    (r : ENRDecode.CheckedRecord) (word : Address) : Prop where
  value : word = BitVec.ofNat 64 (LogDistance.reference q.responder (decodedId r))
  scan : ∃ tr, Scan m word ((m (l.request.base+136)).zeroExtend 64) (l.request.base+140) tr
      (requested q (decodedId r)) ∧ tr.length ≤ 3 ∧
      ∀ p ∈ tr, Inside (⟨p,2⟩ : Region) l.request ∧ p.toNat % 2 = 0

theorem distance_scan {l : Layout} {m : OnAddNode.Bytes} {q : Request}
    {r : ENRDecode.CheckedRecord} {word : Address} (v : l.Valid) (a : RequestAt l m q)
    (result : word = BitVec.ofNat 64 (LogDistance.reference q.responder (decodedId r))) :
    DistanceScan l m q r word := by
  subst word
  exact ⟨rfl,a.search (decodedId r) v⟩

end Discv5.NodesRecord
