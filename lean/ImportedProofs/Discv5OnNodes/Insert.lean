import ImportedProofs.Discv5OnNodes.Address

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open CandidateInsert (Candidate)
open NodesRecord (candidate visible endpointBytes admitted)
open ENREndpoint (nativePort)
open OnAddNode (fields)

theorem extracted_port (p : Option UInt16) :
    ∃ u, (p.map nativePort).getD 0 = nativePort u := by
  cases p with
  | none => exact ⟨0,rfl⟩
  | some v => exact ⟨v,rfl⟩

theorem endpoint_usable (r : ENRDecode.CheckedRecord) (record : NodeAdd.CheckedRecord)
    (yes : (ENREndpoint.reference (fields r)).1 ≠ 0) :
    Usable ⟨candidate record (ENREndpoint.reference (fields r)).2,0⟩ := by
  let f := fields r
  let k := record.publicKey.toArray.toList.map UInt8.toBitVec ++ List.replicate 7 0
  have key : k.length = 40 := by simp [k]
  change ∃ (ep : ShellSockaddr.UDPEndpoint) (pad : Fin 32 → UInt8), _ ∧ (k ++ endpointBytes (ENREndpoint.reference f).2).drop 40 =
    List.ofFn (SendPacket.endpointBytes ep pad)
  rw [← key,List.drop_left]
  have p4 : ∃ u, f.port4 = nativePort u := extracted_port r.udp4
  have p6 : ∃ u, ENREndpoint.selectedPort6 f = nativePort u := by
    unfold ENREndpoint.selectedPort6
    split
    · exact extracted_port r.udp6
    split
    · exact p4
    · exact ⟨0,rfl⟩
  change (ENREndpoint.reference f).1 ≠ 0 at yes
  unfold ENREndpoint.reference at yes ⊢
  split
  · obtain ⟨u,port⟩ := p4
    rw [port]
    exact address_words u 4 _ _ (.inl rfl)
  · split
    · obtain ⟨u,port⟩ := p6
      rw [port]
      exact address_words u 6 _ _ (.inr rfl)
    · rename_i no4 no6
      simp [no4,no6] at yes

def UsableRow (row : NodesRecord.Lookup) :=
  ∀ c ∈ row.active, Usable (visible c)

def UsableLookup (row : Option NodesRecord.Lookup) :=
  ∀ x, row = some x → UsableRow x

theorem inserted_usable {row : NodesRecord.Lookup} (h : UsableRow row)
    (localId : LogDistance.NodeId) {node : CandidateInsert.Node} (fresh : Usable (visible ⟨node,0⟩)) :
    UsableRow { row with
      found := row.found + 1
      active := (CandidateInsert.reference localId row.target node row.active).2 } := by
  intro c hit
  change c ∈ (CandidateInsert.reference localId row.target node row.active).2 at hit
  unfold CandidateInsert.reference at hit
  dsimp only at hit
  split at hit
  · exact h c hit
  · rcases List.mem_append.mp (List.mem_of_mem_take hit) with left | right
    · exact h c (List.mem_of_mem_take left)
    rcases List.mem_cons.mp right with rfl | tail
    · exact fresh
    · exact h c (List.mem_of_mem_drop tail)

end Discv5.OnNodes
