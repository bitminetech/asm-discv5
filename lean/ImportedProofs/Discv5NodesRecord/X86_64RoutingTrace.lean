import ImportedProofs.Discv5NodesRecord.X86_64RouteFields
import ImportedProofs.Discv5OnAddNode.X86_64RoutingTrace

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)
open Discv5.NodeAdd.X86_64 (PublicEq PublicSlotEq payloadBase recordBase inputFields view)

set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

open Discv5.OnAddNode (selected authentication selection valid_length)
open Discv5.OnAddNode.X86_64 (PublicTable record_at decoded field_view reader)

variable {l : Layout} {d : Descriptor l} {g j : Grants} {s t a b : Cpu} {r z : ENRDecode.CheckedRecord}

theorem routing_public
    (left : RouteFields d s a r) (right : RouteFields d t b z)
    (pc : s.rip = t.rip) (same : PublicTable ((reader s).table l.workspace.base) ((reader t).table l.workspace.base)) :
    PublicEq a b r.record z.record := by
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
  have linked : inputFields a = inputFields b := original

  exact {
    pc := by rw [left.pc,right.pc,pc]
    sp := left.spAt.trans right.spAt.symm
    continuation := by rw [left.ret,right.ret,pc]
    scratch := left.scratchAt.trans right.scratchAt.symm
    enrAddress := left.outputAt.trans right.outputAt.symm
    recordAddress := left.recordAt.trans right.recordAt.symm
    payloadAddress := by rw [payloadBase,payloadBase,offA,offB,left.recordAt,right.recordAt]
    payloadLength := lenA.trans lenB.symm
    stateAddress := left.stateAt.trans right.stateAt.symm
    localId := left.table.localId.trans (same.localId.trans right.table.localId.symm)
    nodeId := by rw [da,db]
    sequence := rfl
    endpointProjection := rfl
    layout4 := by rw [linked]
    layout6 := by rw [linked]
    specific6 := by rw [linked]
    inherit4 := by rw [linked]
    zeroPort4 := by rw [linked]
    zeroPort6 := by rw [linked]
    policy := left.table.policy.trans (same.policy.trans right.table.policy.symm)
    now := left.table.now.trans (same.now.trans right.table.now.symm)
    refresh := left.table.nextRefresh.trans (same.refresh.trans right.table.nextRefresh.symm)
    slots := fun i hi => by rw [left.table.rows i hi,right.table.rows i hi]; exact same.slots i hi }

theorem routing_trace {u w : Cpu} {ta tb : List Access}
    (left : RouteFields d s a r) (right : RouteFields d t b z)
    (entryA : NodeAdd.X86_64.Entry g a r.record)
    (entryB : NodeAdd.X86_64.Entry j b z.record)
    (pc : s.rip = t.rip) (same : PublicTable ((reader s).table l.workspace.base) ((reader t).table l.workspace.base))
    (ra : NodeAdd.X86_64.Completed a u ta) (rb : NodeAdd.X86_64.Completed b w tb) : ta = tb := by
  have pub := routing_public left right pc same
  exact NodeAdd.X86_64.public_completed_events entryA entryB pub ra rb

end Discv5.NodesRecord.X86_64
