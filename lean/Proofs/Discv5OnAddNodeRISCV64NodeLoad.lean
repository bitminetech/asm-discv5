import Proofs.Discv5OnAddNodeRISCV64Snapshot
import Proofs.Discv5OnAddNodeStable

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

/-- Immutable linked instructions, their placement and the return site. -/
structure NodeMap (l : Layout) (p : Placement) (s : Machine) (base : Address) (ret : Address) : Prop where
  callerLoaded : Loaded p s base NodeAdd.RISCV64.linkedBytes
  childLoaded : ∀ child, Loaded p s (NodeAdd.RISCV64.childPC base child) (childBytes child)
  logLoaded : Discv5.LogDistance.RISCV64.LoadedImage (view p s) (logCode base).base
  lanLoaded : Loaded p s (lanCode base).base Discv5.IPLAN.RISCV64.imageBytes
  prefixLoaded : Loaded p s (prefixCode base).base Discv5.Model.PrefixEqual.RISCV64.linkedBytes
  textValid : ∀ r ∈ codeRegions base, r.Valid
  codeBelow : 7664 ≤ base.toNat
  alignment : base.toNat % 4 = 0
  linkAligned : ret.toNat % 2 = 0
  linkExecutable : p.executable ret
  linkOutside : ¬Text base ret
  textStack : ∀ t ∈ codeRegions base, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions base, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 4, ¬l.stack.Contains (ret + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (ret + BitVec.ofNat 64 i)

/-- Loader grants hold for any contents of the borrowed workspace and stack. -/
structure NodeLoad (l : Layout) (p : Placement) (s : Machine) (base : Address) : Prop where
  stateAt : stateBase p s = l.state
  prefix4 : (tableView p s).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : (tableView p s).policy.ipv6Prefix.toNat ≤ 128
  aligned : Sail.BitVec.access (Discv5.OnAddNode.RISCV64.childPC base .addNode) 0 = 0#1
  apart : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
    ∀ b, (l.record.Contains b ∨ l.decoder.Contains b ∨ l.output.Contains b ∨ l.stack.Contains b) →
      p.physical a ≠ p.physical b
  mapped : ∀ t : Machine, Live p s t →
    (∀ a : Address, (∀ b, a = p.physical b → ¬l.workspace.Contains b ∧ ¬l.stack.Contains b) →
      t.mem[a.toNat]? = s.mem[a.toNat]?) →
    NodeMap l p t (Discv5.OnAddNode.RISCV64.childPC base .addNode) (sitePC base 49)
  linux : l.wire.size ≤ 300 → ∀ t : Machine, Live p s t →
    (∃ a b, t.regs.get? .x13 = some a ∧ t.regs.get? .x14 = some b) →
    scratchBase t = l.workspace.base → enrBase t = l.output.base → recordBase t = l.record.base →
    stackPointer t = l.childSP → stateBase p t = l.state →
    payloadOffset p t = 24#64 → recordLength p t = l.wire.size →
    Boundary p t (Discv5.OnAddNode.RISCV64.childPC base .addNode)

variable {l : Layout} {p : Placement} {s t : Machine} {base : Address}

theorem NodeLoad.at_call (load : NodeLoad l p s base) (v : l.Valid) (h : HeaderEntry l p s base)
    (live : Live p s t) (pc : t.regs.get? .PC = some (Discv5.OnAddNode.RISCV64.childPC base .addNode))
    (work : t.regs.get? .x10 = some l.workspace.base) (out : t.regs.get? .x11 = some l.output.base)
    (record : t.regs.get? .x12 = some l.record.base) (sp : t.regs.get? .x2 = some l.childSP)
    (ret : t.regs.get? .x1 = some (sitePC base 49))
    (temps : ∃ a b, t.regs.get? .x13 = some a ∧ t.regs.get? .x14 = some b)
    (saved : ∀ i < 13, ∃ value, savedGpr t i = some value)
    (outer : ∀ a : Address, (∀ b, a = p.physical b → ¬l.workspace.Contains b ∧ ¬l.stack.Contains b) →
      t.mem[a.toNat]? = s.mem[a.toNat]?)
    (raw : RecordAt (atBase (view p t) (recordBase t)) l.wire) (small : l.wire.size ≤ 300)
    (unchanged : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      (view p t).byteAt a = (view p s).byteAt a) :
    NodeSite l p t (Discv5.OnAddNode.RISCV64.childPC base .addNode) ∧ TableSame (tableView p t) (tableView p s) := by
  obtain ⟨stateAt,same⟩ := snapshot p v (by rw [h.work]; rfl) (by rw [work]; rfl) load.stateAt unchanged
  have image := load.mapped t live outer
  have lr : continuation t = sitePC base 49 := by simp [continuation,ret]
  obtain ⟨_,offset,len,_⟩ := record_at raw small
  refine ⟨?_,same⟩
  exact {
    x10 := work
    x11 := out
    x12 := record
    x2 := sp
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

end Discv5.OnAddNode.RISCV64
