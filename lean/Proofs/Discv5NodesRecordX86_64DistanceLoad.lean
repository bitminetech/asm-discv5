import Proofs.Discv5NodesRecordX86_64Outer
import Proofs.Discv5NodesRecordX86_64DistanceLoan

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.LogDistance.X86_64 (leftBuffer rightBuffer stackSlot code continuation Authority protectedState readNodeId)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.X86_64 (atBase)

structure DistanceMap (l : Layout) (g : Authority) (s : Cpu) (resumePC : Discv5.Baseline.Address) : Prop where
  loaded : LogDistance.X86_64.ImageLoaded s.rip s.mem
  valid : (code s).Valid
  retSP : canonical (l.childSP+8#64) = true
  loop : canonical (s.rip+7#64) = true
  hit : canonical (s.rip+40#64) = true
  ret : canonical resumePC = true
  exec : ∀ a, (code s).Contains a → g.executable a
  req : ∀ a, l.request.Contains a → g.readable a
  decoded : ∀ a, l.output.Contains a → g.readable a
  link : ∀ a, l.link.Contains a → g.readable a
  outside : ¬(code s).Contains resumePC
  resume : g.executable resumePC

structure DistanceLoad (l : Layout) (g : Authority) (initial : Cpu) : Prop where
  clear : initial.flags.df = false
  mapped : ∀ s : Cpu, s.rip = NodesRecord.X86_64.childPC initial.rip .distance →
    Outer l initial s →
    DistanceMap l g s (sitePC initial.rip 52)

theorem distance_access {l : Layout} {g : Authority} {d : Descriptor l}
    {initial s : Cpu} (v : l.Valid) (h : HeaderEntry l initial)
    (load : DistanceLoad l g initial) (keep : Retained d initial s)
    (here : s.rip = NodesRecord.X86_64.childPC initial.rip .distance)
    (lr : continuation s = sitePC initial.rip 52)
    (live : s.ms = none)
    (sp : s.regs.rsp = l.childSP)
    (df : s.flags.df = initial.flags.df)
    (left : s.regs.rdi = l.request.base)
    (right : s.regs.rsi = l.output.base) :
    LogDistance.X86_64.Entry g s := by
  have codeMap := load.mapped s here (keep.external v h)
  have back := lr
  exact distance_entry v h.target live sp
    (df.trans load.clear) left right codeMap.loaded
    codeMap.valid (by rw [sp]; exact codeMap.retSP) codeMap.loop codeMap.hit
    (by rw [back]; exact codeMap.ret) codeMap.exec codeMap.req codeMap.decoded
    codeMap.link (by rw [back]; exact codeMap.outside) (by rw [back]; exact codeMap.resume)

end Discv5.NodesRecord.X86_64
