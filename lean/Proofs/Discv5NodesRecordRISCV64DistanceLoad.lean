import Proofs.Discv5NodesRecordRISCV64Outer
import Proofs.Discv5NodesRecordRISCV64DistanceLoan

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine pointer rightPointer link textRegion byteLoan
  LoadedImage LinuxBoundary EnvironmentSame readNodeId)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.RISCV64 (atBase)

structure DistanceMap (l : Layout) (p : Placement) (s : Machine) (addr : Discv5.Baseline.Address) (resumePC : Discv5.Baseline.Address) : Prop where
  aligned : addr.toNat % 4 = 0
  valid : (textRegion addr).Valid
  loaded : LoadedImage (view p s) addr
  even : resumePC.toNat % 2 = 0
  outside : ¬(textRegion addr).Contains resumePC
  exec : (view p s).executable resumePC
  req : LinuxBoundary (view p s) s (textRegion addr) (byteLoan l.request.base)
  decoded : LinuxBoundary (view p s) s (textRegion addr) (byteLoan l.output.base)

structure DistanceLoad (l : Layout) (p : Placement) (initial : Machine) (base : Discv5.Baseline.Address) : Prop where
  mapped : ∀ s : Machine, Live p initial s →
    Outer l p initial s →
    DistanceMap l p s (NodesRecord.RISCV64.childPC base .distance) (sitePC base 80)

theorem distance_access {l : Layout} {p : Placement} {base : Discv5.Baseline.Address}
    {initial s : Machine} (v : l.Valid) (h : HeaderEntry l p initial base)
    (load : DistanceLoad l p initial base) (keep : Retained l p base initial s)
    (live : Live p initial s)
    (here : s.regs.get? .PC = some (NodesRecord.RISCV64.childPC base .distance))
    (lr : s.regs.get? .x1 = some (sitePC base 80))
    (sp : s.regs.get? .x2 = some l.childSP)
    (left : s.regs.get? .x10 = some l.request.base)
    (right : s.regs.get? .x11 = some l.output.base) :
    LogDistance.RISCV64.Entry (view p s) s (NodesRecord.RISCV64.childPC base .distance) := by
  have codeMap := load.mapped s live (keep.external h)
  have back : link s = sitePC base 80 := by simp [link,lr]
  exact distance_entry v h.target here sp
    left right codeMap.aligned codeMap.valid
    codeMap.loaded (by rw [back]; exact lr) (by rw [back]; exact codeMap.even) (by rw [back]; exact codeMap.outside)
    (by rw [back]; exact codeMap.exec) codeMap.req codeMap.decoded

end Discv5.NodesRecord.RISCV64
