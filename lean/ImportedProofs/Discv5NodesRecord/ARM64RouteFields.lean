import ImportedProofs.Discv5NodesRecord.ARM64LookupTrace

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


open Discv5.OnAddNode.ARM64 (atBase)
open Discv5.NodeAdd.ARM64 (enrBase recordBase scratchBase stateBase)

structure RouteFields {l : Layout} (d : Descriptor l) (s t : State)
    (r : ENRDecode.CheckedRecord) : Prop where
  selected : OnAddNode.selected decompressKey verifySignature d.wire = some r
  pc : t.pc = childPC s.pc .addNode
  ret : NodeAdd.ARM64.continuation t = sitePC s.pc 112
  spAt : t.sp = l.childSP
  scratchAt : scratchBase t = l.workspace.base
  outputAt : enrBase t = l.output.base
  recordAt : recordBase t = l.record.base
  stateAt : stateBase t = l.state
  table : OnAddNode.TableSame (NodeAdd.ARM64.view t) ((reader s).table l.workspace.base)
  raw : OnAddNode.RecordAt (atBase t.mem (recordBase t)) d.wire
  published : OnAddNode.Published (atBase t.mem (enrBase t)) r

theorem Buffered.route_fields (ready : Buffered d s u r 106)
    (v : l.Valid) (init : Initial l (reader s) q)
    (frame : RoutingFrame l (reader u) (reader s)) :
    RouteFields d s (sendAdd l s.pc u) r := by
  let c := sendAdd l s.pc u
  obtain ⟨state,same⟩ := table_preserved (m := reader u) (n := reader s) v frame init.ptr
  exact ⟨ready.ok,rfl,rfl,ready.sp,rfl,rfl,rfl,state,same,ready.resident.raw,ready.resident.pub⟩

end Discv5.NodesRecord.ARM64
