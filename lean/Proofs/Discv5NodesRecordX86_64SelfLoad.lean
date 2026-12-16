import Proofs.Discv5NodesRecordX86_64Outer
import Proofs.Discv5NodesRecordX86_64SelfLoan

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.Requirements.ByteEqual.X86_64
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.X86_64 (atBase)
open Discv5.LogDistance.X86_64 (readNodeId)

structure SelfMap (l : Layout) (auth : Authority) (s : Cpu) (resumePC : Discv5.Baseline.Address) : Prop where
  image : Model.ByteEqual.X86_64.ImageLoaded s.rip s.mem
  valid : (codeExtent s).Valid
  fetch : Executable auth (codeExtent s)
  state : Readable auth l.selfId
  decoded : Readable auth l.output
  link : Readable auth l.link
  ret : canonical resumePC = true
  exec : auth.exec resumePC
  outside : ∀ i : Fin 14, resumePC ≠ Model.ByteEqual.X86_64.sitePC s.rip i

structure SelfLoad (l : Layout) (auth : Authority) (initial : Cpu) : Prop where
  clear : initial.flags.df = false
  mapped : ∀ s : Cpu, s.rip = NodesRecord.X86_64.childPC initial.rip .equal →
    Outer l initial s →
    SelfMap l auth s (sitePC initial.rip 67)

theorem equal_access {l : Layout} {auth : Authority} {d : Descriptor l}
    {initial s : Cpu} (v : l.Valid) (h : HeaderEntry l initial)
    (load : SelfLoad l auth initial) (keep : Retained d initial s)
    (here : s.rip = NodesRecord.X86_64.childPC initial.rip .equal)
    (lr : returnPC s = sitePC initial.rip 67)
    (live : s.ms = none)
    (sp : s.regs.rsp = l.childSP)
    (df : s.flags.df = initial.flags.df)
    (a : left s = l.selfId.base)
    (b : right s = l.output.base)
    (n : count s = 32) :
    Requirements.ByteEqual.X86_64.Entry auth s := by
  have codeMap := load.mapped s here (keep.external v h)
  have back := lr
  exact equal_entry v h.target live sp
    (df.trans load.clear) a b n
    codeMap.image codeMap.valid codeMap.fetch codeMap.state
    codeMap.decoded codeMap.link (by rw [back]; exact codeMap.ret) (by rw [back]; exact codeMap.exec)
    (by rw [back]; exact codeMap.outside)

end Discv5.NodesRecord.X86_64
