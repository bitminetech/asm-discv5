import Proofs.Discv5NodesRecordX86_64Select
import Proofs.Discv5NodesRecordEndpoint
import Requirements.Discv5ENREndpointX86_64

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline X86
open Discv5.ENREndpoint.X86_64 (Grants code source destination input output readEndpoint continuation)
open Discv5.OnAddNode (Published fields)
open Discv5.OnAddNode.X86_64 (atBase field_view)

variable {l : Layout} {s : Cpu} {g : Grants}

theorem endpoint_entry (v : l.Valid) (target : l.target = .x86_64)
    (live : s.ms = none) (sp : s.regs.rsp = l.childSP)
    (src : ENREndpoint.X86_64.source s = l.output.base) (dst : destination s = l.endpointBuffer.base)
    (image : ENREndpoint.X86_64.ImageLoaded s.rip s.mem) (valid : (code s).Valid)
    (text : (code s).Disjoint l.workspace)
    (ret : canonical (continuation s) = true) (exec : g.executable (continuation s))
    (outside : ¬(code s).Contains (continuation s))
    (fetch : ∀ a, (code s).Contains a → canonical a = true ∧ g.executable a)
    (read : ∀ a, l.output.Contains a → canonical a = true ∧ g.readable a)
    (write : ∀ a, l.workspace.Contains a → canonical a = true ∧ g.writable a)
    (link : ∀ a, l.link.Contains a → canonical a = true ∧ g.readable a) :
    ENREndpoint.X86_64.Entry g s := by
  have inputEq : input s = l.endpointFields := by rw [input,src]; rfl
  have outputEq : output s = l.endpointBuffer := by rw [output,dst]; rfl
  have stackEq : ENREndpoint.X86_64.stack s = l.link := by
    rw [ENREndpoint.X86_64.stack,sp,Layout.link,target]; rfl
  have stackIn := (Layout.stack_partition v).2.1
  refine ⟨image,live,valid,?_,?_,?_,?_,?_,?_,?_,ret,exec,outside,fetch,?_,?_,?_⟩
  · rw [src]; exact Layout.endpoint_source v
  · rw [outputEq]; exact (Layout.endpoint_output v).1
  · rw [stackEq]; exact stackIn.1
  · rw [inputEq,outputEq]; exact Layout.endpoint_apart v
  · rw [outputEq]; exact fun a codeAt hit => text a codeAt ((Layout.endpoint_output v).2 a hit)
  · rw [stackEq,outputEq]; exact stackIn.apart (Layout.endpoint_output v) (OnAddNode.opposite v.workspaceStack)
  · rw [sp,Layout.child_alignment v,target]; rfl
  · rw [inputEq]; exact fun a h => read a ((Layout.endpoint_fields v).2 a h)
  · rw [outputEq]; exact fun a h => write a ((Layout.endpoint_output v).2 a h)
  · rw [stackEq]; exact link

theorem endpoint_run (proof : Equal ENREndpoint.X86_64.requirements) {r : ENRDecode.CheckedRecord}
    (src : ENREndpoint.X86_64.source s = l.output.base) (dst : destination s = l.endpointBuffer.base)
    (published : Published (atBase s.mem l.output.base) r) (entry : ENREndpoint.X86_64.Entry g s) :
    ∃ t events, ENREndpoint.X86_64.Completed s t events ∧ events.length ≤ 32 ∧
      ENREndpoint.X86_64.kept t = ENREndpoint.X86_64.kept s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      (t.regs.rax,readEndpoint t.mem l.endpointBuffer.base) = ENREndpoint.reference (fields r) ∧
      ∀ a, ¬l.endpointBuffer.Contains a → t.mem.read a = s.mem.read a := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [ENREndpoint.X86_64.requirements] at term ref abi safe
  obtain ⟨t,events,done,bound,_⟩ := term g s entry
  obtain ⟨kept,_,sp⟩ := abi g s t events entry done
  have frame := (safe g s t events entry done).2
  have result := (ref g s t events entry done).1
  rw [src,dst,field_view published] at result
  rw [output,dst] at frame
  exact ⟨t,events,done,bound,kept,sp,result,frame⟩

end Discv5.NodesRecord.X86_64
