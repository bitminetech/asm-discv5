import Proofs.Discv5NodesRecordRISCV64Outer
import Proofs.Discv5NodesRecordRISCV64InsertAccess

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode.RISCV64 (reader)
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64 (Kept)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateInsert.RISCV64

structure InsertMap (l : Layout) (p : Placement) (s : Machine) (addr : Discv5.Baseline.Address) (ret : Discv5.Baseline.Address) : Prop where
  textValid : ∀ r ∈ text addr, r.Valid
  textDisjoint : (text addr).Pairwise Region.Disjoint
  alignment : addr.toNat % 4 = 0
  calleeBelow : 10272 ≤ addr.toNat
  loaded : CandidateInsert.RISCV64.ImageLoaded p s addr image
  calleeLoaded : ∀ callee, CandidateInsert.RISCV64.ImageLoaded p s (CandidateInsert.RISCV64.childPC addr callee) (childImage callee)
  linkAligned : ret.toNat % 2 = 0
  linkExecutable : p.executable ret
  linkOutside : ¬InputCode addr ret

/-- Static placement and platform permissions, independent of mutable data. -/
structure InsertLoad (l : Layout) (p : Placement) (initial : Machine) (base : Discv5.Baseline.Address) : Prop where
  mapped : ∀ s : Machine, Live p initial s →
    Outer l p initial s →
    InsertMap l p s (NodesRecord.RISCV64.childPC base .insert) (sitePC base 125)
  linux : ∀ s : Machine, Live p initial s → s.regs.get? .x2 = some l.childSP →
    s.regs.get? .x10 = some l.workspace.base →
    s.regs.get? .x11 = some l.lookup →
    s.regs.get? .x12 = some l.view.base →
    (reader p s).word (l.workspace.base+8#64) = l.state →
    peerCount (reader p s) l.lookup ≤ 16 →
    Boundary p s (NodesRecord.RISCV64.childPC base .insert)

theorem insert_access {l : Layout} {p : Placement} {base : Discv5.Baseline.Address}
    {initial s : Machine} {idx : Nat} (v : l.Valid)
    (h : HeaderEntry l p initial base) (load : InsertLoad l p initial base)
    (keep : Retained l p base initial s)
    (live : Live p initial s)
    (pc : s.regs.get? .PC = some (NodesRecord.RISCV64.childPC base .insert)) (ra : s.regs.get? .x1 = some (sitePC base 125))
    (slot : l.lookupIndex = some idx)
    (sp : s.regs.get? .x2 = some l.childSP)
    (workAt : s.regs.get? .x10 = some l.workspace.base)
    (rowAt : s.regs.get? .x11 = some l.lookup)
    (nodeAt : s.regs.get? .x12 = some l.view.base)
    (ptr : (reader p s).word (l.workspace.base+8#64) = l.state)
    (bound : peerCount (reader p s) l.lookup ≤ 16)
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value) :
    CandidateInsert.RISCV64.Entry p s (NodesRecord.RISCV64.childPC base .insert) := by
  have image := load.mapped s live (keep.external h)
  have back : link s = sitePC base 125 := by simp [link,ra]
  exact insert_entry v h.target slot sp workAt rowAt nodeAt
    ptr bound pc
    image.textValid image.textDisjoint image.alignment
    image.calleeBelow image.loaded image.calleeLoaded
    saved (by rw [back]; exact ra) (by rw [back]; exact image.linkAligned)
    (by rw [back]; exact image.linkExecutable) (by rw [back]; exact image.linkOutside) (load.linux s live sp workAt rowAt nodeAt ptr bound)

end Discv5.NodesRecord.RISCV64
