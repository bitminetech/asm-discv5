import Proofs.Discv5NodesRecordRISCV64Outer
import Proofs.Discv5NodesRecordRISCV64Route
import Proofs.Discv5NodesRecordSnapshot
import Proofs.Discv5OnAddNodeRISCV64NodeLoad

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Discv5.OnAddNode (TableSame RecordAt)
open Discv5.OnAddNode.RISCV64 (NodeMap NodeSite reader atBase record_at)

structure RoutingLoad (l : Layout) (wire : ByteArray) (code : Region) (p : Placement) (s : Machine) (base : Address) : Prop where
  prefix4 : ((reader p s).table l.workspace.base).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : ((reader p s).table l.workspace.base).policy.ipv6Prefix.toNat ≤ 128
  mapped : ∀ t : Machine, Live p s t →
    Outer l p s t →
    NodeMap (l.routing wire code) p t (NodesRecord.RISCV64.childPC base .addNode) (sitePC base 133)
  linux : wire.size ≤ 300 → ∀ t : Machine, Live p s t →
    (∃ a b, t.regs.get? .x13 = some a ∧ t.regs.get? .x14 = some b) →
    scratchBase t = l.workspace.base → enrBase t = l.output.base → recordBase t = l.record.base →
    stackPointer t = l.childSP → stateBase p t = l.state →
    payloadOffset p t = 24#64 → recordLength p t = wire.size →
    Boundary p t (NodesRecord.RISCV64.childPC base .addNode)

variable {l : Layout} {wire : ByteArray} {code : Region} {s t : Machine} {p : Placement} {base : Address}

theorem routing_access (load : RoutingLoad l wire code p s base)
    (h : HeaderEntry l p s base) (keep : Retained l p base s t)
    (live : Live p s t) (pc : t.regs.get? .PC = some (NodesRecord.RISCV64.childPC base .addNode))
    (work : t.regs.get? .x10 = some l.workspace.base) (out : t.regs.get? .x11 = some l.output.base)
    (record : t.regs.get? .x12 = some l.record.base) (sp : t.regs.get? .x2 = some l.childSP)
    (ret : t.regs.get? .x1 = some (sitePC base 133))
    (temps : ∃ a b, t.regs.get? .x13 = some a ∧ t.regs.get? .x14 = some b)
    (saved : ∀ i < 13, ∃ value, savedGpr t i = some value)
    (recordAt : RecordAt (atBase (view p t) l.record.base) wire) (small : wire.size ≤ 300)
    (ptr : (reader p t).word (l.workspace.base+8#64) = l.state)
    (preserved : TableSame ((reader p t).table l.workspace.base) ((reader p s).table l.workspace.base)) :
    NodeSite (l.routing wire code) p t (NodesRecord.RISCV64.childPC base .addNode) := by
  have image := load.mapped t live (keep.external h)
  have stateAt : stateBase p t = l.state := by
    change (reader p t).word (((t.regs.get? .x10).getD 0)+8#64) = _
    rw [work,Option.getD_some]
    exact ptr
  have same : TableSame (tableView p t) ((reader p s).table l.workspace.base) := by
    change TableSame ((reader p t).table ((t.regs.get? .x10).getD 0)) _
    rw [work,Option.getD_some]
    exact preserved
  have lr : continuation t = sitePC base 133 := by simp [continuation,ret]
  have raw : RecordAt (atBase (view p t) (recordBase t)) wire := by
    rw [show recordBase t = l.record.base by simp [recordBase,record]]
    exact recordAt
  obtain ⟨_,offset,len,_⟩ := record_at raw small
  exact {
    x10 := work
    x11 := out
    x12 := record
    x2 := by rw [Layout.routing_child]; exact sp
    stateAt := stateAt
    pc := pc
    callerLoaded := image.callerLoaded
    childLoaded := image.childLoaded
    logLoaded := image.logLoaded
    lanLoaded := image.lanLoaded
    prefixLoaded := image.prefixLoaded
    textValid := image.textValid
    codeBelow := image.codeBelow
    alignment := image.alignment
    prefix4 := by rw [same.policy]; exact load.prefix4
    prefix6 := by rw [same.policy]; exact load.prefix6
    saved := saved
    linkReg := by rw [lr]; exact ret
    linkAligned := by rw [lr]; exact image.linkAligned
    linkExecutable := by rw [lr]; exact image.linkExecutable
    linkOutside := by rw [lr]; exact image.linkOutside
    platform := load.linux small t live temps (by simp [scratchBase,work]) (by simp [enrBase,out])
      (by simp [recordBase,record]) (by simp [stackPointer,sp]) stateAt offset len
    textStack := image.textStack
    textState := image.textState
    linkBytes := by rw [lr]; exact image.linkBytes }

end Discv5.NodesRecord.RISCV64
