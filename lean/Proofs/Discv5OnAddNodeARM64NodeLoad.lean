import Proofs.Discv5OnAddNodeARM64Snapshot
import Proofs.Discv5OnAddNodeStable

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64
open Discv5.NodeAdd.ARM64

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

/-- Immutable linked instructions, their placement and the return site. -/
structure NodeMap (l : Layout) (s : State) (ret : Address) : Prop where
  ownImage : NodeAdd.ARM64.ImageLoaded s.pc s.mem
  enrImage : Discv5.ENREndpoint.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .equal) s.mem
  findImage : Discv5.NodeFind.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .find) s.mem
  fitsImage : Discv5.IPFits.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .fits) s.mem
  bucketImage : Discv5.Bucket.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .bucket) s.mem
  countImage : Discv5.Model.NodeCount.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .count) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .zero) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (NodeAdd.ARM64.childPC s.pc .copy) s.mem
  logImage : Discv5.LogDistance.ARM64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.ARM64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.ARM64.ImageLoaded (prefixCode s).base s.mem
  below : 8768 ≤ s.pc.toNat
  textValid : ∀ r ∈ codeRegions s, r.Valid
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains ret
  textStack : ∀ t ∈ codeRegions s, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions s, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 4, ¬l.stack.Contains (ret + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (ret + BitVec.ofNat 64 i)

/-- Loader grants hold for any contents of the borrowed workspace and stack. -/
structure NodeLoad (l : Layout) (s : State) : Prop where
  stateAt : stateBase s = l.state
  prefix4 : (view s).policy.ipv4Prefix.toNat≤32
  prefix6 : (view s).policy.ipv6Prefix.toNat≤128
  readStack : s.mem.canRead l.stack.base l.stack.size = true
  writeStack : s.mem.canWrite l.stack.base l.stack.size = true
  readState : s.mem.canRead l.stateRegion.base l.stateRegion.size = true
  writeState : s.mem.canWrite l.stateRegion.base l.stateRegion.size = true
  readWorkspace : s.mem.canRead l.workspace.base l.workspace.size = true
  mapped : ∀ t : State, t.pc = (Discv5.OnAddNode.ARM64.childPC s.pc .addNode) →
    (∀ a, t.mem.perm a = s.mem.perm a) →
    (∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.cells a = s.mem.cells a) →
    NodeMap l t (sitePC s.pc 37)

private theorem read_kept {m n : Memory} (same : ∀ a, n.perm a = m.perm a)
    (eager : ∀ a, m.isLazyFree a = false → n.isLazyFree a = false)
    {addr : Address} {size : Nat} (read : m.canRead addr size = true) :
    n.canRead addr size = true := by
  have preserve (a : Address) (k : Nat) (h : m.allNoLazyFree a k = true) :
      n.allNoLazyFree a k = true := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Memory.allNoLazyFree] at h
      have pair := Bool.and_eq_true_iff.mp h
      rw [Memory.allNoLazyFree]
      simp [eager a (by simpa using pair.1),ih _ pair.2]
  rw [Memory.canRead,same_grant same]
  unfold Memory.canRead at read
  obtain ⟨grant,ready⟩ := Bool.and_eq_true_iff.mp read
  exact Bool.and_eq_true_iff.mpr ⟨grant,preserve _ _ ready⟩

variable {l : Layout} {s t : State}

theorem NodeLoad.at_call (load : NodeLoad l s) (v : l.Valid) (h : HeaderEntry l s)
    (live : t.status = .Running) (pc : t.pc = (Discv5.OnAddNode.ARM64.childPC s.pc .addNode))
    (work : t.readReg64 .x0 = l.workspace.base) (out : t.readReg64 .x1 = l.output.base)
    (record : t.readReg64 .x2 = l.record.base) (sp : t.sp = l.childSP)
    (ret : NodeAdd.ARM64.continuation t = sitePC s.pc 37)
    (perm : ∀ a, t.mem.perm a = s.mem.perm a)
    (eager : ∀ a, s.mem.isLazyFree a = false → t.mem.isLazyFree a = false)
    (outer : ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.cells a = s.mem.cells a)
    (unchanged : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      t.mem.read8 a = s.mem.read8 a) :
    NodeSite l t ∧ TableSame (view t) (view s) := by
  obtain ⟨stateAt,same⟩ := snapshot v h.work work load.stateAt unchanged
  have image := load.mapped t pc perm outer
  have code := h.save.callerImage 37
  refine ⟨?_,same⟩
  exact {
    scratchAt := work
    outputAt := out
    recordAt := record
    spAt := sp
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
    returnExec := by rw [ret,Memory.canExec,same_grant perm]; exact code.2.1
    returnOutside := by rw [ret]; exact image.returnOutside
    readStack := read_kept perm eager load.readStack
    writeStack := by rw [Memory.canWrite,same_grant perm]; exact load.writeStack
    readState := read_kept perm eager load.readState
    writeState := by rw [Memory.canWrite,same_grant perm]; exact load.writeState
    readWorkspace := read_kept perm eager load.readWorkspace
    textStack := image.textStack
    textState := image.textState
    linkBytes := by rw [ret]; exact image.linkBytes }

end Discv5.OnAddNode.ARM64
