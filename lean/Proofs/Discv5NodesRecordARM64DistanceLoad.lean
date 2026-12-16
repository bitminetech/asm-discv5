import Proofs.Discv5NodesRecordARM64Outer
import Proofs.Discv5NodesRecordARM64DistanceLoan

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.LogDistance.ARM64 (leftBuffer rightBuffer code continuation Preserves readNodeId)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.ARM64 (atBase)

structure DistanceMap (l : Layout) (s : State) (resumePC : Discv5.Baseline.Address) : Prop where
  loaded : LogDistance.ARM64.ImageLoaded s.pc s.mem
  valid : (code s).Valid
  outside : ¬(code s).Contains resumePC
  aligned : resumePC.toNat % 4 = 0
  exec : s.mem.canExec resumePC 4 = true

structure DistanceLoad (l : Layout) (initial : State) : Prop where
  req : initial.mem.canRead l.request.base 152 = true
  decoded : initial.mem.canRead l.output.base 3208 = true
  mapped : ∀ s : State, s.pc = NodesRecord.ARM64.childPC initial.pc .distance →
    (∀ a, s.mem.perm a = initial.mem.perm a) → Outer l initial s →
    DistanceMap l s (sitePC initial.pc 65)

theorem distance_access {l : Layout}
    {initial s : State} (v : l.Valid) (h : HeaderEntry l initial)
    (load : DistanceLoad l initial) (keep : Retained l initial s)
    (reads : Reads initial.mem s.mem)
    (here : s.pc = NodesRecord.ARM64.childPC initial.pc .distance)
    (lr : continuation s = sitePC initial.pc 65)
    (live : s.status = .Running)
    (sp : s.sp = l.childSP)
    (left : s.readReg64 .x0 = l.request.base)
    (right : s.readReg64 .x1 = l.output.base) :
    LogDistance.ARM64.Entry s := by
  have codeMap := load.mapped s here keep.perm (keep.external v h)
  have back := lr
  exact distance_entry v h.target live sp
    left right codeMap.loaded codeMap.valid
    (reads _ _ load.req) (reads _ _ load.decoded) (by rw [back]; exact codeMap.outside) (by rw [back]; exact codeMap.aligned)
    (by rw [back]; exact codeMap.exec)

end Discv5.NodesRecord.ARM64
