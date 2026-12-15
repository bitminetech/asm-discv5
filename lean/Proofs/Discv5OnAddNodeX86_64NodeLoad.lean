import Proofs.Discv5OnAddNodeX86_64Snapshot
import Proofs.Discv5OnAddNodeStable

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

/-- Immutable linked instructions, their placement and the return site. -/
structure NodeMap (l : Layout) (g : Grants) (s : Cpu) (ret : Address) : Prop where
  ownImage : NodeAdd.X86_64.ImageLoaded s.rip s.mem
  endpointImage : Discv5.ENREndpoint.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .equal) s.mem
  findImage : Discv5.NodeFind.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .find) s.mem
  fitsImage : Discv5.IPFits.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .fits) s.mem
  bucketImage : Discv5.Bucket.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .bucket) s.mem
  countImage : Discv5.Model.NodeCount.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .count) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .zero) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (NodeAdd.X86_64.childPC s.rip .copy) s.mem
  logImage : Discv5.LogDistance.X86_64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.X86_64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixCode s).base s.mem
  codeBelow : 8544 ≤ s.rip.toNat
  codeValid : ∀ r ∈ codeRegions s, r.Valid
  codeGrant : ∀ r ∈ codeRegions s, Executable g r
  returnExecutable : g.exec ret
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains ret
  textStack : ∀ t ∈ codeRegions s, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions s, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 1, ¬l.stack.Contains (ret + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (ret + BitVec.ofNat 64 i)

/-- Loader grants hold for any contents of the borrowed workspace and stack. -/
structure NodeLoad (l : Layout) (g : Grants) (s : Cpu) : Prop where
  stateAt : stateBase s = l.state
  prefix4 : (view s).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : (view s).policy.ipv6Prefix.toNat ≤ 128
  readStack : Readable g l.stack
  writeStack : Writable g l.stack
  readState : Readable g l.stateRegion
  writeState : Writable g l.stateRegion
  readWorkspace : Readable g l.workspace
  clear : s.flags.df = false
  valid : canonical (Discv5.OnAddNode.X86_64.childPC s.rip .addNode) = true
  mapped : ∀ t : Cpu, t.rip = (Discv5.OnAddNode.X86_64.childPC s.rip .addNode) →
    (∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.read a = s.mem.read a) →
    NodeMap l g t (sitePC s.rip 31)

variable {l : Layout} {g : Grants} {s t : Cpu}

theorem NodeLoad.at_call (load : NodeLoad l g s) (v : l.Valid) (h : HeaderEntry l s)
    (live : t.ms = none) (clear : t.flags.df = false) (pc : t.rip = (Discv5.OnAddNode.X86_64.childPC s.rip .addNode))
    (work : t.regs.rdi = l.workspace.base) (out : t.regs.rsi = l.output.base)
    (record : t.regs.rdx = l.record.base) (sp : t.regs.rsp = l.childSP)
    (ret : NodeAdd.X86_64.continuation t = sitePC s.rip 31)
    (outer : ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.read a = s.mem.read a)
    (unchanged : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      t.mem.read a = s.mem.read a) :
    NodeSite l g t ∧ TableSame (view t) (view s) := by
  obtain ⟨stateAt,same⟩ := snapshot v h.work work load.stateAt unchanged
  have image := load.mapped t pc outer
  refine ⟨?_,same⟩
  exact {
    scratchAt := work
    outputAt := out
    recordAt := record
    spAt := sp
    stateAt := stateAt
    running := live
    directionClear := clear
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
    returnCanonical := by rw [ret]; exact h.canonicalExit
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

end Discv5.OnAddNode.X86_64
