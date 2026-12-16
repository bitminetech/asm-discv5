import Proofs.Discv5NodesRecordARM64Select
import Proofs.Discv5NodesRecordEndpoint
import Requirements.Discv5ENREndpointARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline Arm64
open Discv5.ENREndpoint.ARM64 (code source destination link input output readEndpoint)
open Discv5.OnAddNode (Published fields)
open Discv5.OnAddNode.ARM64 (atBase field_view)

variable {l : Layout} {s : State}

theorem endpoint_entry (v : l.Valid) (target : l.target = .arm64)
    (live : s.status = .Running) (sp : s.sp = l.childSP)
    (src : ENREndpoint.ARM64.source s = l.output.base) (dst : destination s = l.endpointBuffer.base)
    (image : ENREndpoint.ARM64.ImageLoaded s.pc s.mem) (valid : (code s).Valid)
    (text : (code s).Disjoint l.workspace)
    (aligned : (link s).toNat % 4 = 0) (exec : s.mem.canExec (link s) 4 = true)
    (outside : ¬(code s).Contains (link s))
    (read : s.mem.canRead l.output.base l.output.size = true)
    (write : s.mem.canWrite l.workspace.base l.workspace.size = true) :
    ENREndpoint.ARM64.Entry s := by
  have inputEq : input s = l.endpointFields := by rw [input,src]; rfl
  have outputEq : output s = l.endpointBuffer := by rw [output,dst]; rfl
  refine ⟨image,live,valid,?_,?_,?_,?_,?_,?_,?_,aligned,exec,outside⟩
  · rw [src]; exact Layout.endpoint_source v
  · rw [outputEq]; exact (Layout.endpoint_output v).1
  · rw [inputEq]
    exact ENREndpoint.ARM64.canRead_slice _ _ 80 48 _ (by change 80+48 ≤ 3208; decide) read
  · rw [outputEq,Layout.endpoint_base]
    exact subgrant (off := 13240) write (by have := v.workspaceRoom; omega)
  · rw [inputEq,outputEq]; exact Layout.endpoint_apart v
  · rw [outputEq]; exact fun a codeAt hit => text a codeAt ((Layout.endpoint_output v).2 a hit)
  · rw [sp,Layout.child_alignment v,target]; rfl

theorem endpoint_run (proof : Equal ENREndpoint.ARM64.requirements) {r : ENRDecode.CheckedRecord}
    (src : ENREndpoint.ARM64.source s = l.output.base) (dst : destination s = l.endpointBuffer.base)
    (published : Published (atBase s.mem l.output.base) r) (entry : ENREndpoint.ARM64.Entry s) :
    ∃ t events, ENREndpoint.ARM64.Completed s t events ∧ events.length ≤ 23 ∧
      ENREndpoint.ARM64.kept t = ENREndpoint.ARM64.kept s ∧
      (t.readReg64 .x0,readEndpoint t.mem l.endpointBuffer.base) = ENREndpoint.reference (fields r) ∧
      (∀ a, ¬l.endpointBuffer.Contains a → t.mem.cells a = s.mem.cells a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [ENREndpoint.ARM64.requirements] at term ref abi safe
  obtain ⟨t,events,done,bound,_⟩ := term s entry
  obtain ⟨_,frame,perm⟩ := safe s t events entry done
  have result := (ref s t events entry done).1
  rw [src,dst,field_view published] at result
  rw [output,dst] at frame
  exact ⟨t,events,done,bound,(abi s t events entry done).1,result,frame,perm⟩

end Discv5.NodesRecord.ARM64
