import ImportedProofs.Discv5OnAddNode.ARM64History

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)
open Discv5.NodeAdd.ARM64 (PublicEq PublicSlotEq payloadBase recordBase recordOffset expectedEndpoint endpointLinked enrBase spilled_frame view)

set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

/-- Only the routing information used by NodeAdd is public. Identifiers
    of vacant slots and every row's unused data remain unconstrained. -/
structure PublicTable (m n : NodeAdd.Table) : Prop where
  localId : m.localId = n.localId
  policy : m.policy = n.policy
  now : m.now = n.now
  refresh : m.nextRefresh = n.nextRefresh
  slots : ∀ i < Discv5.Reference.NodeCount.slots, PublicSlotEq (m.slots i) (n.slots i)

variable {l : Layout} {s t a b : State} {r z : ENRDecode.CheckedRecord}

theorem routing_public
    (left : Admitted l s a r) (right : Admitted l t b z)
    (entryA : NodeAdd.ARM64.Entry a r.record)
    (entryB : NodeAdd.ARM64.Entry b z.record)
    (pc : s.pc = t.pc) (same : PublicTable (view s) (view t)) :
    PublicEq a b r.record z.record := by
  have records := Option.some.inj (left.selected.symm.trans right.selected)
  subst z
  have ok : selected ENRDecode.decompressKey ENRDecode.verifySignature l.wire = some r := left.selected
  have size := (authentication (selection.mp ok).2.2).keySize
  have small := (valid_length ok).2
  obtain ⟨_,offA,lenA,bytesA⟩ := record_at left.raw small
  obtain ⟨_,offB,lenB,bytesB⟩ := record_at right.raw small
  have da := decoded (wire := l.wire) left.published size bytesA
  have db := decoded (wire := l.wire) right.published size bytesB
  have original := (field_view left.published).trans (field_view right.published).symm
  have linked : ENREndpoint.ARM64.fields (endpointLinked a).mem (enrBase a) =
      ENREndpoint.ARM64.fields (endpointLinked b).mem (enrBase b) :=
    ((spilled_frame entryA 6 (by decide)).enrFields entryA).trans
      (original.trans ((spilled_frame entryB 6 (by decide)).enrFields entryB).symm)
  have endpoint : expectedEndpoint a = expectedEndpoint b := by rw [expectedEndpoint,expectedEndpoint,original]

  exact {
    pc := by rw [left.pc,right.pc,pc]
    sp := left.site.spAt.trans right.site.spAt.symm
    continuation := by rw [left.ret,right.ret,pc]
    scratch := left.site.scratchAt.trans right.site.scratchAt.symm
    enrAddress := left.site.outputAt.trans right.site.outputAt.symm
    recordAddress := left.site.recordAt.trans right.site.recordAt.symm
    payloadAddress := by rw [payloadBase,payloadBase,recordOffset,recordOffset,offA,offB,left.site.recordAt,right.site.recordAt]
    recordLength := lenA.trans lenB.symm
    stateAddress := left.site.stateAt.trans right.site.stateAt.symm
    tableAddress := by change NodeAdd.ARM64.stateBase a + 2096#64 = NodeAdd.ARM64.stateBase b + 2096#64; rw [left.site.stateAt,right.site.stateAt]
    localId := left.table.localId.trans (same.localId.trans right.table.localId.symm)
    nodeId := by rw [da,db]
    sequence := rfl
    endpoint := endpoint
    endpointProjection := rfl
    endpointLayout4 := by rw [linked]
    endpointLayout6 := by rw [linked]
    endpointSpecific6 := by rw [linked]
    endpointInherit4 := by rw [linked]
    endpointPort4Zero := by rw [linked]
    endpointPort6Zero := by rw [linked]
    policy := left.table.policy.trans (same.policy.trans right.table.policy.symm)
    now := left.table.now.trans (same.now.trans right.table.now.symm)
    refresh := left.table.nextRefresh.trans (same.refresh.trans right.table.nextRefresh.symm)
    slots := fun i hi => by rw [left.table.rows i hi,right.table.rows i hi]; exact same.slots i hi }

theorem routing_trace {u w : State} {ta tb : List NodeAdd.ARM64.Event}
    (left : Admitted l s a r) (right : Admitted l t b z)
    (entryA : NodeAdd.ARM64.Entry a r.record)
    (entryB : NodeAdd.ARM64.Entry b z.record)
    (pc : s.pc = t.pc) (same : PublicTable (view s) (view t))
    (ra : NodeAdd.ARM64.Completed a u ta) (rb : NodeAdd.ARM64.Completed b w tb) : ta = tb := by
  have pub := routing_public left right entryA entryB pc same
  have children : NodeAdd.ARM64.CheckedChildren :=
    ⟨ARM64.discv5_enr_endpoint.equal, ARM64.discv5_equal.equal,
      ARM64.discv5_node_find.equal, ARM64.discv5_ip_fits.equal,
      ARM64.discv5_bucket.equal, ARM64.discv5_node_count.equal,
      ARM64.discv5_zero.equal, ARM64.discv5_copy.equal⟩
  exact NodeAdd.ARM64.public_completed_trace_agrees entryA entryB children pub ra rb

end Discv5.OnAddNode.ARM64
