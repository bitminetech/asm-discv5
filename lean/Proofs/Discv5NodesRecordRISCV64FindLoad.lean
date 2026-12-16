import Proofs.Discv5NodesRecordRISCV64Outer
import Proofs.Discv5NodesRecordRISCV64FindAccess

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
open Discv5.CandidateFind.RISCV64

structure FindMap (l : Layout) (p : Placement) (s : Machine) (addr : Discv5.Baseline.Address) (ret : Discv5.Baseline.Address) : Prop where
  aligned : addr.toNat % 4 = 0
  caller : Loaded p s addr
  callee : Model.ByteEqual.RISCV64.ImageMapped (view p s) (target addr)
  valid : (CandidateFind.RISCV64.callerCode addr).Valid
  child : (calleeCode addr).Valid
  below : 10048 ≤ addr.toNat
  apart : (calleeCode addr).Disjoint (CandidateFind.RISCV64.callerCode addr)
  code : (CandidateFind.RISCV64.callerCode addr).Disjoint l.childStack
  other : (calleeCode addr).Disjoint l.childStack
  align : ret.toNat % 2 = 0
  exec : p.executable ret
  separateReturn : ¬InputCode addr ret
  away : ∀ i < 4, ¬l.childStack.Contains (ret + BitVec.ofNat 64 i)

/-- Static placement and platform permissions, independent of mutable data. -/
structure FindLoad (l : Layout) (p : Placement) (initial : Machine) (base : Discv5.Baseline.Address) : Prop where
  mapped : ∀ s : Machine, Live p initial s →
    Outer l p initial s →
    FindMap l p s (NodesRecord.RISCV64.childPC base .find) (sitePC base 115)
  linux : ∀ s : Machine, Live p initial s → s.regs.get? .x2 = some l.childSP →
    s.regs.get? .x10 = some l.lookup →
    s.regs.get? .x11 = some l.view.base →
    Boundary p s (NodesRecord.RISCV64.childPC base .find)

theorem find_access {l : Layout} {p : Placement} {base : Discv5.Baseline.Address}
    {initial s : Machine} {request : Request} {idx : Nat} (v : l.Valid)
    (h : HeaderEntry l p initial base) (load : FindLoad l p initial base)
    (keep : Retained l p base initial s)
    (live : Live p initial s)
    (pc : s.regs.get? .PC = some (NodesRecord.RISCV64.childPC base .find)) (ra : s.regs.get? .x1 = some (sitePC base 115))
    (slot : l.lookupIndex = some idx)
    (prior : Initial l (reader p initial) request)
    (before : Unchanged l (reader p s) (reader p initial))
    (sp : s.regs.get? .x2 = some l.childSP)
    (left : s.regs.get? .x10 = some l.lookup)
    (right : s.regs.get? .x11 = some l.view.base)
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value) :
    CandidateFind.RISCV64.Entry p s (NodesRecord.RISCV64.childPC base .find) := by
  have image := load.mapped s live (keep.external h)
  have back : link s = sitePC base 115 := by simp [link,ra]
  exact find_entry v h.target slot prior before pc image.aligned
    sp left right
    image.caller image.callee image.valid
    image.child image.below image.apart
    image.code image.other (by rw [back]; exact ra)
    (by rw [back]; exact image.align) (by rw [back]; exact image.exec) (by rw [back]; exact image.separateReturn)
    (by rw [back]; exact image.away) saved (load.linux s live sp left right)

end Discv5.NodesRecord.RISCV64
