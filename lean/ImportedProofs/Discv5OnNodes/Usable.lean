import ImportedProofs.Discv5OnNodes.Insert

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open CandidateInsert (Candidate)
open NodesRecord (Lookup lookupView visible)

theorem usable_transport {a b : Option Lookup}
    (eq : a.map lookupView = b.map lookupView) (ok : UsableLookup b) : UsableLookup a := by
  intro row hit c mem
  rw [hit,Option.map_some] at eq
  cases b with
  | none => contradiction
  | some prior =>
    have order : row.active.map visible = prior.active.map visible :=
      congrArg (fun pair => pair.2.2) (Option.some.inj eq)
    have inside : visible c ∈ prior.active.map visible := order ▸ List.mem_map_of_mem mem
    obtain ⟨d,hd,matchId⟩ := List.mem_map.mp inside
    rw [← matchId]
    exact ok prior rfl d hd

theorem accepted_usable {i : NodesRecord.Input} (ok : UsableLookup i.lookup)
    (record : NodeAdd.CheckedRecord) (ep : ENREndpoint.Endpoint)
    (fresh : Usable ⟨NodesRecord.candidate record ep,0⟩) :
    UsableLookup (NodesRecord.accepted i record ep).lookup := by
  unfold NodesRecord.accepted
  dsimp only
  cases present : i.lookup with
  | none => exact fun _ eq => by contradiction
  | some row =>
    dsimp only
    split
    · intro y eq
      cases eq
      exact ok row present
    · intro y eq
      cases eq
      apply inserted_usable (ok row present)
      rw [NodesRecord.canonical_project]
      exact fresh

theorem checked_usable {i : NodesRecord.Input} (ok : UsableLookup i.lookup)
    (wire : ByteArray) (r : ENRDecode.CheckedRecord) :
    UsableLookup (NodesRecord.checked i wire r).lookup := by
  unfold NodesRecord.checked
  split
  · dsimp only
    split
    · rename_i accepted
      apply accepted_usable ok
      apply endpoint_usable
      simp only [NodesRecord.admitted,Bool.and_eq_true,bne_iff_ne] at accepted
      exact accepted.1.1.1
    · exact ok
  · exact ok

theorem reference_usable {i : NodesRecord.Input} (ok : UsableLookup i.lookup)
    (dec : OnAddNode.Decompress) (verify : OnAddNode.Verify) (x : Item) :
    UsableLookup (NodesRecord.reference dec verify i x).lookup := by
  unfold NodesRecord.reference
  split
  · exact ok
  · split
    · exact ok
    · exact checked_usable ok _ _

end Discv5.OnNodes
