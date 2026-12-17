import ImportedProofs.Discv5OnNodes.PolicyFrame

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader TableSame)
open NodeAdd (Table Decision CheckedRecord)
open NodesRecord (Descriptor Request inputAt)
open ENRDecode (decompressKey verifySignature)
open Reference.NodeCount (slotAddress slots)

variable {l : NodesRecord.Layout} {m n : Reader} {a b : Table}
    {d : Descriptor l} {r : ENRDecode.CheckedRecord} {q : Request}

structure Updates (l : NodesRecord.Layout) (m : Reader) (a : Table) : Prop where
  timer : m.word (l.state+168#64) = a.nextRefresh
  slot : ∀ j < slots, m.slot (slotAddress (l.state+2096#64) j) = a.slots j

theorem Updates.transfer (h : Updates l m a) (same : TableSame a b) : Updates l m b :=
  ⟨h.timer.trans same.nextRefresh,fun j fit => (h.slot j fit).trans (same.rows j fit)⟩

theorem same_revise (h : TableSame a b) (r : CheckedRecord) (decision : Decision) :
    TableSame (revise a r decision) (revise b r decision) := by
  refine ⟨h.localId,h.address,h.now,?_,h.policy,?_⟩
  · cases decision <;> simp only [revise,NodeAdd.refreshTime,h.nextRefresh,h.now]
  intro j fit
  cases decision <;> simp only [revise,h.rows j fit,h.now]

theorem FrameEq.after (same : FrameEq l m n) (v : l.Valid) (init : NodesRecord.Initial l n q)
    (r : CheckedRecord) (decision : Decision)
    (h : Updates l m (revise (n.table l.workspace.base) r decision)) :
    TableSame (m.table l.workspace.base) (revise (n.table l.workspace.base) r decision) := by
  have work := same.context v
  have ptr : m.word (l.workspace.base+8#64) = l.state :=
    (work.slice 8 8 (by decide)).word.trans init.ptr
  have clock : m.word (l.workspace.base+24#64) = n.word (l.workspace.base+24#64) :=
    (work.slice 24 8 (by decide)).word
  refine ⟨?_,?_,clock,?_,?_,?_⟩
  · simp only [Reader.table,revise,ptr,init.ptr,same.self_id v]
  · simp only [Reader.table,revise,ptr,init.ptr]
  · change m.word (m.word (l.workspace.base+8#64)+168#64) = _
    rw [ptr]
    exact h.timer
  · simp only [Reader.table,revise,ptr,init.ptr,same.policy v]
  · intro j fit
    change m.slot (slotAddress (m.word (l.workspace.base+8#64)+2096#64) j) = _
    rw [ptr]
    exact h.slot j fit

theorem Updates.applied (same : FrameEq l m n) (v : l.Valid) (init : NodesRecord.Initial l n q)
    (entry : TableSame a (n.table l.workspace.base))
    (ok : OnAddNode.selected decompressKey verifySignature d.wire = some r)
    (h : Updates l m (revise a (OnAddNode.routed d.wire r (NodesRecord.accepted_key ok))
      (decision (inputAt l n q) l.descriptor))) :
    RoutingAgreement (m.table l.workspace.base) (applyItem q (n.table l.workspace.base) l.descriptor) := by
  change RoutingAgreement (m.table l.workspace.base)
    (applyItem (inputAt l n q).request (inputAt l n q).table l.descriptor)
  rw [applyItem,delivery_ok ok,decision_canonical]
  exact routing_agreement (same.after v init _ _ (h.transfer (same_revise entry _ _)))

end Discv5.OnNodes
