import Proofs.Discv5NodesRecordPrefix
import Proofs.Discv5NodesRecordCandidate

namespace Discv5.NodesRecord

open Discv5.OnAddNode (Decompress Verify fields routed selected)
open EthLib.Serialization.Rlp (Item)
open Discv5.ENRDecode (CheckedRecord)

variable {d : Decompress} {v : Verify} {r : CheckedRecord} {wire : ByteArray}
  {items : List Item} {n : BitVec 64} {i : Input}

theorem accepted_key (ok : selected d v wire = some r) : r.publicKey.size = 33 :=
  (OnAddNode.authentication (OnAddNode.selection.mp ok).2.2).keySize

theorem checked_list (view : ListView items n)
    (ok : selected d v (view.header ++ view.payload) = some r) :
    let record := routed (view.header ++ view.payload) r (accepted_key ok)
    let endpoint := ENREndpoint.reference (fields r)
    reference d v i (.list items) =
      if admitted i record.id endpoint then accepted i record endpoint.2 else ignored i := by
  simp only [reference, view.wire, ok, checked, dif_pos (accepted_key ok)]

theorem admitted_iff {id : NodeAdd.NodeId} {ep : BitVec 64 × ENREndpoint.Endpoint} :
    admitted i id ep = true ↔ ep.1 ≠ 0 ∧ 1024 < ep.2.port.toNat ∧
      LogDistance.reference i.request.responder id ∈ i.request.distances ∧ id ≠ i.table.localId := by
  simp [admitted, requested, and_assoc]

theorem no_lookup {record : NodeAdd.CheckedRecord} {ep : ENREndpoint.Endpoint}
    (empty : i.lookup = none) :
    accepted i record ep = ⟨NodeAdd.reference i.table record, none, none⟩ := by
  simp [accepted, empty]

theorem known {record : NodeAdd.CheckedRecord} {ep : ENREndpoint.Endpoint} {l : Lookup}
    (someLookup : i.lookup = some l)
    (seen : CandidateInsert.alreadyKnown (candidate record ep) l.active = true) :
    accepted i record ep = ⟨NodeAdd.reference i.table record, some l, none⟩ := by
  simp [accepted, someLookup, seen]

theorem fresh {record : NodeAdd.CheckedRecord} {ep : ENREndpoint.Endpoint} {l : Lookup}
    (someLookup : i.lookup = some l)
    (unseen : CandidateInsert.alreadyKnown (candidate record ep) l.active = false) :
    let node := candidate record ep
    let updated := CandidateInsert.reference i.table.localId l.target node l.active
    accepted i record ep =
      ⟨NodeAdd.reference i.table record, some { l with found := l.found + 1, active := updated.2 },
        EmitFound.reference i.capacity i.used (NodeAdd.idBytes record.id) record.enr⟩ := by
  simp [accepted, someLookup, unseen]

end Discv5.NodesRecord
