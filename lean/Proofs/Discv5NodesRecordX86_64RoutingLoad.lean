import Proofs.Discv5NodesRecordX86_64Outer
import Proofs.Discv5NodesRecordX86_64Route
import Proofs.Discv5NodesRecordSnapshot
import Proofs.Discv5OnAddNodeX86_64NodeLoad

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Discv5.OnAddNode (TableSame RecordAt)
open Discv5.OnAddNode.X86_64 (NodeMap NodeSite reader atBase)

structure RoutingLoad (l : Layout) (wire : ByteArray) (code : Region) (g : Grants) (s : Cpu) : Prop where
  prefix4 : ((reader s).table l.workspace.base).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : ((reader s).table l.workspace.base).policy.ipv6Prefix.toNat ≤ 128
  readStack : Readable g (l.routing wire code).stack
  writeStack : Writable g (l.routing wire code).stack
  readState : Readable g l.stateRegion
  writeState : Writable g l.stateRegion
  readWorkspace : Readable g l.workspace
  clear : s.flags.df = false
  valid : canonical (NodesRecord.X86_64.childPC s.rip .addNode) = true
  exit : canonical (sitePC s.rip 96) = true
  mapped : ∀ t : Cpu, t.rip = NodesRecord.X86_64.childPC s.rip .addNode →
    Outer l s t →
    NodeMap (l.routing wire code) g t (sitePC s.rip 96)

variable {l : Layout} {wire : ByteArray} {code : Region} {s t : Cpu} {d : Descriptor l} {g : Grants}

theorem routing_access (load : RoutingLoad l wire code g s) (v : l.Valid)
    (h : HeaderEntry l s) (keep : Retained d s t)
    (live : t.ms = none) (df : t.flags.df = s.flags.df) (pc : t.rip = (NodesRecord.X86_64.childPC s.rip .addNode))
    (work : t.regs.rdi = l.workspace.base) (out : t.regs.rsi = l.output.base)
    (record : t.regs.rdx = l.record.base) (sp : t.regs.rsp = l.childSP)
    (ret : NodeAdd.X86_64.continuation t = sitePC s.rip 96)
    (ptr : (reader t).word (l.workspace.base+8#64) = l.state)
    (preserved : TableSame ((reader t).table l.workspace.base) ((reader s).table l.workspace.base)) :
    NodeSite (l.routing wire code) g t := by
  have image := load.mapped t pc (keep.external v h)
  have stateAt : stateBase t = l.state := by
    change (reader t).word (t.regs.rdi+8#64) = _
    rw [work]
    exact ptr
  have same : TableSame (view t) ((reader s).table l.workspace.base) := by
    change TableSame ((reader t).table t.regs.rdi) _
    rw [work]
    exact preserved
  exact {
    scratchAt := work
    outputAt := out
    recordAt := record
    spAt := by rw [Layout.routing_child]; exact sp
    stateAt := stateAt
    running := live
    directionClear := df.trans load.clear
    ownImage := image.ownImage
    endpointImage := image.endpointImage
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
    codeBelow := image.codeBelow
    prefix4 := by rw [same.policy]; exact load.prefix4
    prefix6 := by rw [same.policy]; exact load.prefix6
    codeValid := image.codeValid
    codeGrant := image.codeGrant
    returnCanonical := by rw [ret]; exact load.exit
    returnExecutable := by rw [ret]; exact image.returnExecutable
    returnOutside := by rw [ret]; exact image.returnOutside
    readStack := load.readStack
    writeStack := load.writeStack
    readState := load.readState
    writeState := load.writeState
    readWorkspace := load.readWorkspace
    textStack := image.textStack
    textState := image.textState
    linkBytes := by rw [ret]; exact image.linkBytes }

end Discv5.NodesRecord.X86_64
