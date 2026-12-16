import Proofs.Discv5NodesRecordARM64Outer
import Proofs.Discv5NodesRecordARM64Endpoint

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline Arm64
open Discv5.ENREndpoint.ARM64 (code source destination link input output readEndpoint)
open Discv5.OnAddNode (Published fields)
open Discv5.OnAddNode.ARM64 (atBase field_view)

structure EndpointMap (l : Layout) (s : State) (resumePC : Discv5.Baseline.Address) : Prop where
  image : ENREndpoint.ARM64.ImageLoaded s.pc s.mem
  valid : (code s).Valid
  text : (code s).Disjoint l.workspace
  aligned : resumePC.toNat % 4 = 0
  exec : s.mem.canExec resumePC 4 = true
  outside : ¬(code s).Contains resumePC

structure EndpointLoad (l : Layout) (initial : State) : Prop where
  read : initial.mem.canRead l.output.base l.output.size = true
  write : initial.mem.canWrite l.workspace.base l.workspace.size = true
  mapped : ∀ s : State, s.pc = NodesRecord.ARM64.childPC initial.pc .endpoint →
    (∀ a, s.mem.perm a = initial.mem.perm a) → Outer l initial s →
    EndpointMap l s (sitePC initial.pc 55)

theorem endpoint_access {l : Layout}
    {initial s : State} (v : l.Valid) (h : HeaderEntry l initial)
    (load : EndpointLoad l initial) (keep : Retained l initial s)
    (reads : Reads initial.mem s.mem)
    (here : s.pc = NodesRecord.ARM64.childPC initial.pc .endpoint)
    (lr : link s = sitePC initial.pc 55)
    (live : s.status = .Running)
    (sp : s.sp = l.childSP)
    (src : ENREndpoint.ARM64.source s = l.output.base)
    (dst : destination s = l.endpointBuffer.base) :
    ENREndpoint.ARM64.Entry s := by
  have codeMap := load.mapped s here keep.perm (keep.external v h)
  have back := lr
  exact endpoint_entry v h.target live sp
    src dst codeMap.image codeMap.valid
    codeMap.text (by rw [back]; exact codeMap.aligned) (by rw [back]; exact codeMap.exec) (by rw [back]; exact codeMap.outside)
    (reads _ _ load.read) (by rw [Memory.canWrite,same_grant keep.perm]; exact load.write)

end Discv5.NodesRecord.ARM64
