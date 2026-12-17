import ImportedProofs.Discv5OnNodes.KeyInsert

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open NodesRecord (Lookup ignored checked candidate admitted)

structure RecordAgreement (a b : NodesRecord.Input) : Prop where
  localId : a.table.localId = b.table.localId
  request : a.request = b.request
  rows : a.lookup.map lookupKeys = b.lookup.map lookupKeys
  capacity : a.capacity = b.capacity
  used : a.used = b.used

structure RecordChange (a b : NodesRecord.Result) : Prop where
  keys : a.lookup.map lookupKeys = b.lookup.map lookupKeys
  action : a.action = b.action

variable {a b : NodesRecord.Input}

theorem RecordAgreement.skip (h : RecordAgreement a b) :
    RecordChange (ignored a) (ignored b) := ⟨h.rows,rfl⟩

theorem RecordAgreement.add (h : RecordAgreement a b) (r : NodeAdd.CheckedRecord)
    (ep : ENREndpoint.Endpoint) : RecordChange (NodesRecord.accepted a r ep) (NodesRecord.accepted b r ep) := by
  have rows := h.rows
  unfold NodesRecord.accepted
  dsimp only
  cases left : a.lookup <;> cases right : b.lookup <;>
    simp only [left,right,Option.map_some,Option.map_none,Option.some.injEq] at rows
  · exact ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  · rename_i x y
    have target : x.target = y.target := congrArg Prod.fst rows
    have keys := congrArg Prod.snd rows
    dsimp only [lookupKeys] at keys
    dsimp only
    rw [known_keys keys,h.localId,target,h.capacity,h.used]
    split
    · exact ⟨congrArg some rows,rfl⟩
    · constructor
      · simp only [Option.map_some,lookupKeys,insert_keys keys]
      · rfl

theorem RecordAgreement.check (h : RecordAgreement a b) (wire : ByteArray)
    (r : ENRDecode.CheckedRecord) :
    RecordChange (checked a wire r) (checked b wire r) := by
  have same (id ep) : admitted a id ep = admitted b id ep := by
    rw [admitted,admitted,h.request,h.localId]
  unfold checked
  split
  · dsimp only
    rw [same]
    split
    · exact h.add _ _
    · exact h.skip
  · exact h.skip

theorem RecordAgreement.step (h : RecordAgreement a b)
    (dec : OnAddNode.Decompress) (verify : OnAddNode.Verify) (x : Item) :
    RecordChange (NodesRecord.reference dec verify a x) (NodesRecord.reference dec verify b x) := by
  unfold NodesRecord.reference
  split
  · exact h.skip
  · split
    · exact h.skip
    · exact h.check _ _

end Discv5.OnNodes
