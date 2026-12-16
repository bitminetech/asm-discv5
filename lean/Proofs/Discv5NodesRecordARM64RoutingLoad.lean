import Proofs.Discv5NodesRecordARM64Outer
import Proofs.Discv5NodesRecordARM64Route
import Proofs.Discv5NodesRecordSnapshot
import Proofs.Discv5OnAddNodeARM64NodeLoad

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64
open Discv5.NodeAdd.ARM64

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Discv5.OnAddNode (TableSame RecordAt)
open Discv5.OnAddNode.ARM64 (NodeMap NodeSite reader atBase)

structure RoutingLoad (l : Layout) (wire : ByteArray) (code : Region) (s : State) : Prop where
  prefix4 : ((reader s).table l.workspace.base).policy.ipv4Prefix.toNat≤32
  prefix6 : ((reader s).table l.workspace.base).policy.ipv6Prefix.toNat≤128
  readStack : s.mem.canRead (l.routing wire code).stack.base (l.routing wire code).stack.size = true
  writeStack : s.mem.canWrite (l.routing wire code).stack.base (l.routing wire code).stack.size = true
  readState : s.mem.canRead l.stateRegion.base l.stateRegion.size = true
  writeState : s.mem.canWrite l.stateRegion.base l.stateRegion.size = true
  readWorkspace : s.mem.canRead l.workspace.base l.workspace.size = true
  mapped : ∀ t : State, t.pc = NodesRecord.ARM64.childPC s.pc .addNode →
    (∀ a, t.mem.perm a = s.mem.perm a) → Outer l s t →
    NodeMap (l.routing wire code) t (sitePC s.pc 112)

variable {l : Layout} {wire : ByteArray} {code : Region} {s t : State}

theorem routing_access (load : RoutingLoad l wire code s) (v : l.Valid)
    (h : HeaderEntry l s) (keep : Retained l s t)
    (reads : Reads s.mem t.mem)
    (live : t.status = .Running) (pc : t.pc = (NodesRecord.ARM64.childPC s.pc .addNode))
    (work : t.readReg64 .x0 = l.workspace.base) (out : t.readReg64 .x1 = l.output.base)
    (record : t.readReg64 .x2 = l.record.base) (sp : t.sp = l.childSP)
    (ret : NodeAdd.ARM64.continuation t = sitePC s.pc 112)
    (ptr : (reader t).word (l.workspace.base+8#64) = l.state)
    (preserved : TableSame ((reader t).table l.workspace.base) ((reader s).table l.workspace.base)) :
    NodeSite (l.routing wire code) t := by
  have image := load.mapped t pc keep.perm (keep.external v h)
  have stateAt : stateBase t = l.state := by
    change (reader t).word ((t.readReg64 .x0)+8#64) = _
    rw [work]
    exact ptr
  have same : TableSame (view t) ((reader s).table l.workspace.base) := by
    change TableSame ((reader t).table (t.readReg64 .x0)) _
    rw [work]
    exact preserved
  have code := h.save.callerImage 112
  exact {
    scratchAt := work
    outputAt := out
    recordAt := record
    spAt := by rw [Layout.routing_child]; exact sp
    stateAt := stateAt
    running := live
    ownImage := image.ownImage
    enrImage := image.enrImage
    equalImage := image.equalImage
    findImage := image.findImage
    fitsImage := image.fitsImage
    bucketImage := image.bucketImage
    countImage := image.countImage
    zeroImage := image.zeroImage
    copyImage := image.copyImage
    logImage := image.logImage
    lanImage := image.lanImage
    prefixImage := image.prefixImage
    below := image.below
    prefix4 := by rw [same.policy]; exact load.prefix4
    prefix6 := by rw [same.policy]; exact load.prefix6
    textValid := image.textValid
    returnAligned := by rw [ret]; exact code.1
    returnExec := by rw [ret,Memory.canExec,same_grant keep.perm]; exact code.2.1
    returnOutside := by rw [ret]; exact image.returnOutside
    readStack := reads _ _ load.readStack
    writeStack := by rw [Memory.canWrite,same_grant keep.perm]; exact load.writeStack
    readState := reads _ _ load.readState
    writeState := by rw [Memory.canWrite,same_grant keep.perm]; exact load.writeState
    readWorkspace := reads _ _ load.readWorkspace
    textStack := image.textStack
    textState := image.textState
    linkBytes := by rw [ret]; exact image.linkBytes }

end Discv5.NodesRecord.ARM64
