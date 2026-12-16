import ImportedProofs.Discv5NodesRecord.RISCV64RouteFields
import ImportedProofs.Discv5OnAddNode.RISCV64RoutingTrace

namespace Discv5.NodesRecord.RISCV64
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

open Discv5.OnAddNode (selected authentication selection valid_length)
open Discv5.OnAddNode.RISCV64 (PublicTable record_at decoded field_view reader)

variable {l : Layout} {d : Descriptor l} {p q : Placement} {base : Address} {s t a b : Machine} {r z : ENRDecode.CheckedRecord}

theorem routing_public
    (left : RouteFields d p base s a r) (right : RouteFields d q base t b z)
    (same : PublicTable ((reader p s).table l.workspace.base) ((reader q t).table l.workspace.base)) :
    PublicEq p q a b r.record z.record := by
  have records := Option.some.inj (left.selected.symm.trans right.selected)
  subst z
  have ok : selected ENRDecode.decompressKey ENRDecode.verifySignature d.wire = some r := left.selected
  have size := (authentication (selection.mp ok).2.2).keySize
  have small := (valid_length ok).2
  obtain ⟨_,offA,lenA,bytesA⟩ := record_at left.raw small
  obtain ⟨_,offB,lenB,bytesB⟩ := record_at right.raw small
  have da := decoded (wire := d.wire) left.published size bytesA
  have db := decoded (wire := d.wire) right.published size bytesB
  have original := (field_view left.published).trans (field_view right.published).symm
  have linked : endpointFields p a = endpointFields q b := original
  have ra : recordBase a = l.record.base := left.recordAt
  have rb : recordBase b = l.record.base := right.recordAt
  have addr : NodeAdd.RISCV64.tableBase p a = NodeAdd.RISCV64.tableBase q b := by
    change NodeAdd.RISCV64.stateBase p a + 2096#64 = NodeAdd.RISCV64.stateBase q b + 2096#64
    rw [left.stateAt,right.stateAt]
  exact {
    sp := left.spAt.trans right.spAt.symm
    continuation := left.ret.trans right.ret.symm
    scratch := left.scratchAt.trans right.scratchAt.symm
    enrAddress := left.outputAt.trans right.outputAt.symm
    recordAddress := ra.trans rb.symm
    payloadAddress := by rw [payloadBase,payloadBase,payloadOffset,payloadOffset,offA,offB,ra,rb]
    payloadLength := lenA.trans lenB.symm
    stateAddress := left.stateAt.trans right.stateAt.symm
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
    (left : RouteFields d p base s a r) (right : RouteFields d q base t b z)
    (entryA : NodeAdd.RISCV64.Entry p a (childPC base .addNode) r.record)
    (entryB : NodeAdd.RISCV64.Entry q b (childPC base .addNode) z.record)
    (same : PublicTable ((reader p s).table l.workspace.base) ((reader q t).table l.workspace.base))
    (ra : NodeAdd.RISCV64.Completed (childPC base .addNode) a u ta) (rb : NodeAdd.RISCV64.Completed (childPC base .addNode) b w tb) : ta = tb := by
  have pub := routing_public left right same
  exact NodeAdd.RISCV64.completed_public_trace
    (fun _ _ _ _ entry _ frame loans => NodeAdd.RISCV64.fits_boundary entry frame loans)
    (fun _ _ _ _ => NodeAdd.RISCV64.count_platform) _ _ _ _ _ _ _ _ _ _ _ entryA entryB pub ra rb

end Discv5.NodesRecord.RISCV64
