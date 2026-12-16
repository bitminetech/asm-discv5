import Proofs.Discv5NodesRecordARM64Outer
import Proofs.Discv5NodesRecordARM64SelfLoan

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Requirements.ByteEqual.ARM64
open Discv5.Model.ByteEqual.ARM64 (readable Preserves)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.ARM64 (atBase)
open Discv5.LogDistance.ARM64 (readNodeId)

structure SelfMap (l : Layout) (s : State) (resumePC : Discv5.Baseline.Address) : Prop where
  image : Model.ByteEqual.ARM64.ImageLoaded s.pc s.mem
  valid : (codeExtent s).Valid
  aligned : resumePC.toNat % 4 = 0
  exec : s.mem.canExec resumePC 4 = true
  outside : ∀ i : Fin 11, resumePC ≠ s.pc + BitVec.ofNat 64 (4*i.val)

structure SelfLoad (l : Layout) (initial : State) : Prop where
  state : readable initial.mem l.selfId.base 32
  decoded : readable initial.mem l.output.base 32
  mapped : ∀ s : State, s.pc = NodesRecord.ARM64.childPC initial.pc .equal →
    (∀ a, s.mem.perm a = initial.mem.perm a) → Outer l initial s →
    SelfMap l s (sitePC initial.pc 79)

theorem equal_access {l : Layout}
    {initial s : State} (v : l.Valid) (h : HeaderEntry l initial)
    (load : SelfLoad l initial) (keep : Retained l initial s)
    (reads : Reads initial.mem s.mem)
    (here : s.pc = NodesRecord.ARM64.childPC initial.pc .equal)
    (lr : returnPC s = sitePC initial.pc 79)
    (live : s.status = .Running)
    (sp : s.sp = l.childSP)
    (a : left s = l.selfId.base)
    (b : right s = l.output.base)
    (n : count s = 32) :
    Requirements.ByteEqual.ARM64.Entry s := by
  have codeMap := load.mapped s here keep.perm (keep.external v h)
  have back := lr
  exact equal_entry v h.target live sp
    a b n codeMap.image
    codeMap.valid (fun i hi => reads _ _ (load.state i hi)) (fun i hi => reads _ _ (load.decoded i hi)) (by rw [back]; exact codeMap.aligned)
    (by rw [back]; exact codeMap.exec) (by rw [back]; exact codeMap.outside)

end Discv5.NodesRecord.ARM64
