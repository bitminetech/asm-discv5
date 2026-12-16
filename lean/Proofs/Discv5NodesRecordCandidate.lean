import Reference.Discv5NodesRecord

namespace Discv5.NodesRecord

open Discv5.CandidateInsert (Node Candidate alreadyKnown position)
open Discv5.LogDistance (NodeId)

abbrev Bytes := List (BitVec 8)

def privateView (record : NodeAdd.CheckedRecord) (ep : ENREndpoint.Endpoint)
    (gap : Bytes) : Node :=
  ⟨record.id, record.publicKey.toArray.toList.map UInt8.toBitVec ++ gap ++ endpointBytes ep⟩

def visible (entry : Candidate) : Candidate :=
  let bytes := entry.peer.publicKeyAndEndpoint
  let clean := bytes.take 33 ++ List.replicate 7 0 ++ bytes.drop 40
  ⟨⟨entry.peer.id, clean⟩,entry.state⟩

variable {record : NodeAdd.CheckedRecord} {ep : ENREndpoint.Endpoint} {gap : Bytes}

theorem private_width (width : gap.length = 7) :
    (privateView record ep gap).publicKeyAndEndpoint.length = 72 := by
  have size : (endpointBytes ep).length = 32 := by rfl
  simp [privateView, width, size]

private theorem mask_gap (key tail : Bytes) (keyWidth : key.length = 33) (width : gap.length = 7) :
    (key ++ gap ++ tail).take 33 ++ List.replicate 7 0 ++ (key ++ gap ++ tail).drop 40 =
      key ++ List.replicate 7 0 ++ tail := by
  have skip : (key ++ gap).length = 40 := by simp [keyWidth, width]
  have first : (key ++ gap ++ tail).take 33 = key := by
    rw [List.append_assoc, ← keyWidth, List.take_left]
  rw [first, ← skip, List.drop_left]

theorem private_project (width : gap.length = 7) (state : BitVec 64) :
    visible ⟨privateView record ep gap, state⟩ = ⟨candidate record ep, state⟩ := by
  unfold visible privateView candidate
  simp only [mask_gap (record.publicKey.toArray.toList.map UInt8.toBitVec) (endpointBytes ep) (by simp) width]

theorem canonical_project (record : NodeAdd.CheckedRecord) (ep : ENREndpoint.Endpoint)
    (state : BitVec 64) : visible ⟨candidate record ep, state⟩ = ⟨candidate record ep, state⟩ :=
  private_project (gap := List.replicate 7 0) (by simp) state

theorem same_position (target : NodeId) (active : List Candidate) :
    position target (privateView record ep gap) active = position target (candidate record ep) active :=
  rfl

/-- Candidate insertion copies 104 bytes. Neither the returned flag nor the
semantic list of entries can depend on the private seven-byte gap. -/
theorem projected_insert (width : gap.length = 7) (self target : NodeId) (active : List Candidate) :
    let raw := CandidateInsert.reference self target (privateView record ep gap) active
    let ref := CandidateInsert.reference self target (candidate record ep) active
    raw.1 = ref.1 ∧ raw.2.map visible = ref.2.map visible := by
  have known : alreadyKnown (privateView record ep gap) active =
      alreadyKnown (candidate record ep) active := rfl
  simp only [CandidateInsert.reference, same_position, known,
    show (privateView record ep gap).id = (candidate record ep).id from rfl]
  split <;> split <;> try contradiction
  · exact ⟨rfl,rfl⟩
  · constructor
    · rfl
    · simp only [List.map_take, List.map_append, List.map_cons, private_project width,
        canonical_project]

end Discv5.NodesRecord
