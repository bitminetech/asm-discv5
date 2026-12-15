import ImportedProofs.Discv5OnAddNode.RISCV64History

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)
open Discv5.NodeAdd.RISCV64 (PublicEq PublicSlotEq payloadBase recordBase payloadOffset endpointFields tableView scratchBase stackPointer enrBase)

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

variable {l : Layout} {p q : Placement} {base : Address} {s t a b : Machine} {r z : ENRDecode.CheckedRecord}

theorem routing_public
    (left : Admitted l p base s a r) (right : Admitted l q base t b z)
    (same : PublicTable (tableView p s) (tableView q t)) :
    PublicEq p q a b r.record z.record := by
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
  have linked : endpointFields p a = endpointFields q b := original
  have ra : recordBase a = l.record.base := by simp [recordBase,left.site.x12]
  have rb : recordBase b = l.record.base := by simp [recordBase,right.site.x12]
  have addr : NodeAdd.RISCV64.tableBase p a = NodeAdd.RISCV64.tableBase q b := by
    change NodeAdd.RISCV64.stateBase p a + 2096#64 = NodeAdd.RISCV64.stateBase q b + 2096#64
    rw [left.site.stateAt,right.site.stateAt]
  exact {
    sp := by simp [stackPointer,left.site.x2,right.site.x2]
    continuation := left.ret.trans right.ret.symm
    scratch := by simp [scratchBase,left.site.x10,right.site.x10]
    enrAddress := by simp [enrBase,left.site.x11,right.site.x11]
    recordAddress := ra.trans rb.symm
    payloadAddress := by rw [payloadBase,payloadBase,payloadOffset,payloadOffset,offA,offB,ra,rb]
    payloadLength := lenA.trans lenB.symm
    stateAddress := left.site.stateAt.trans right.site.stateAt.symm
    tableAddress := addr
    localId := left.table.localId.trans (same.localId.trans right.table.localId.symm)
    nodeId := by rw [da,db]
    sequence := rfl
    endpointProjection := rfl
    layout4 := by rw [linked]
    layout6 := by rw [linked]
    specific6 := by rw [linked]
    inherit4 := by rw [linked]
    nonzero4 := by rw [linked]
    nonzero6 := by rw [linked]
    policy := left.table.policy.trans (same.policy.trans right.table.policy.symm)
    now := left.table.now.trans (same.now.trans right.table.now.symm)
    refresh := left.table.nextRefresh.trans (same.refresh.trans right.table.nextRefresh.symm)
    slots := fun i hi => by rw [left.table.rows i hi,right.table.rows i hi]; exact same.slots i hi }

theorem routing_trace {u w : Machine} {ta tb : List Access}
    (left : Admitted l p base s a r) (right : Admitted l q base t b z)
    (entryA : NodeAdd.RISCV64.Entry p a (childPC base .addNode) r.record)
    (entryB : NodeAdd.RISCV64.Entry q b (childPC base .addNode) z.record)
    (same : PublicTable (tableView p s) (tableView q t))
    (ra : NodeAdd.RISCV64.Completed (childPC base .addNode) a u ta) (rb : NodeAdd.RISCV64.Completed (childPC base .addNode) b w tb) : ta = tb := by
  have pub := routing_public left right same
  exact NodeAdd.RISCV64.completed_public_trace
    (fun _ _ _ _ entry _ frame loans => NodeAdd.RISCV64.fits_boundary entry frame loans)
    (fun _ _ _ _ => NodeAdd.RISCV64.count_platform) _ _ _ _ _ _ _ _ _ _ _ entryA entryB pub ra rb

end Discv5.OnAddNode.RISCV64
