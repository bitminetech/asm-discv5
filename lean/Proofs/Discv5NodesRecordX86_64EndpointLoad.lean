import Proofs.Discv5NodesRecordX86_64Outer
import Proofs.Discv5NodesRecordX86_64Endpoint

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline X86
open Discv5.ENREndpoint.X86_64 (Grants code source destination input output readEndpoint continuation)
open Discv5.OnAddNode (Published fields)
open Discv5.OnAddNode.X86_64 (atBase field_view)

structure EndpointMap (l : Layout) (g : Grants) (s : Cpu) (resumePC : Discv5.Baseline.Address) : Prop where
  image : ENREndpoint.X86_64.ImageLoaded s.rip s.mem
  valid : (code s).Valid
  text : (code s).Disjoint l.workspace
  ret : canonical resumePC = true
  exec : g.executable resumePC
  outside : ¬(code s).Contains resumePC
  fetch : ∀ a, (code s).Contains a → canonical a = true ∧ g.executable a
  read : ∀ a, l.output.Contains a → canonical a = true ∧ g.readable a
  write : ∀ a, l.workspace.Contains a → canonical a = true ∧ g.writable a
  link : ∀ a, l.link.Contains a → canonical a = true ∧ g.readable a

structure EndpointLoad (l : Layout) (g : Grants) (initial : Cpu) : Prop where
  mapped : ∀ s : Cpu, s.rip = NodesRecord.X86_64.childPC initial.rip .endpoint →
    Outer l initial s →
    EndpointMap l g s (sitePC initial.rip 45)

theorem endpoint_access {l : Layout} {g : Grants} {d : Descriptor l}
    {initial s : Cpu} (v : l.Valid) (h : HeaderEntry l initial)
    (load : EndpointLoad l g initial) (keep : Retained d initial s)
    (here : s.rip = NodesRecord.X86_64.childPC initial.rip .endpoint)
    (lr : continuation s = sitePC initial.rip 45)
    (live : s.ms = none)
    (sp : s.regs.rsp = l.childSP)
    (src : ENREndpoint.X86_64.source s = l.output.base)
    (dst : destination s = l.endpointBuffer.base) :
    ENREndpoint.X86_64.Entry g s := by
  have codeMap := load.mapped s here (keep.external v h)
  have back := lr
  exact endpoint_entry v h.target live sp
    src dst codeMap.image codeMap.valid
    codeMap.text (by rw [back]; exact codeMap.ret) (by rw [back]; exact codeMap.exec) (by rw [back]; exact codeMap.outside)
    codeMap.fetch codeMap.read codeMap.write codeMap.link

end Discv5.NodesRecord.X86_64
