import Proofs.Discv5OnAddNodeARM64CopyRun
import Proofs.Discv5OnAddNodeCapacity

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation offset_in read32_agrees stack)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def invokeTrace (l : Layout) (base : Address) : List Access :=
  [mark base 23,mark base 24,mark base 25,⟨sitePC base 26,none,some (l.decoder.base,8)⟩,
   mark base 27,mark base 28,mark base 29,mark base 30]

def invoke (l : Layout) (base : Address) (s : State) :=
  let a := (s.writeReg64 .x1 13536).writeReg64 .x1 l.decoder.base
  let b := (a.writeReg64 (.gpr 9) 10240).writeReg64 .x0 l.record.base
  let c := (b.writeReg64 .x2 2264).writeReg64 .x2 l.output.base
  let d := c.writeReg64 .lr (sitePC base 31)
  (d.setMem (s.mem.write64 l.decoder.base 10240)).setPC (childPC base .decode)

variable {l : Layout} {s t : State}

theorem CopyResume.cursor (post : CopyResume l s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace) : Cursor s 23 t := by
  refine ⟨post.pc,post.live,?_⟩
  intro i
  obtain ⟨align,exec,encoded⟩ := h.save.callerImage i
  refine ⟨align,?_,?_⟩
  · rw [Memory.canExec,same_grant post.perm]
    exact exec
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    have inside : (callerCode s).Contains (sitePC s.pc i + BitVec.ofNat 64 j) := by
      rw [sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
      apply offset_in h.save.callerCodeValid
      change 4*i.val+j < 176
      have := i.isLt
      omega
    exact (post.frame _ (fun hit => text _ inside ((Layout.record_inside v).2 _ hit))).trans
      (spilled_cells h.save (opposite h.save.stackSeparate _ inside))

theorem invoke_run (post : CopyResume l s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace)
    (write : s.mem.canWrite l.workspace.base l.workspace.size = true) :
    Replay s.pc (continuation s) t (invokeTrace l s.pc) (invoke l s.pc t) := by
  have c23 := post.cursor v h text
  obtain ⟨r23,c24⟩ := c23.reg (j := 24) h.save 1 13536 rfl rfl rfl
  obtain ⟨r24,c25⟩ := c24.reg (j := 25) h.save 1 l.decoder.base (by
    refine (add_gpr s.pc _ .x1 (.gpr 28) .x1).trans ?_
    exact congrArg (fun x => ((update t 1 13536 (sitePC s.pc 24)).writeReg64 .x1
      (x+13536#64)).advancePC) post.work) rfl rfl
  obtain ⟨r25,c26⟩ := c25.reg (j := 26) h.save 9 10240 rfl rfl rfl
  have grant : t.mem.canWrite l.decoder.base 8 = true := by
    rw [Memory.canWrite,same_grant post.perm]
    exact subgrant (off := 13536) write (by have := v.workspaceRoom; omega)
  obtain ⟨r26,c27⟩ := c26.store (j := 27) h.save 9 1 0 l.decoder.base 10240
    (BitVec.add_zero _) rfl rfl rfl grant
    (fun i hi hit => text _ hit ((Layout.decoder_inside v).2 _ (Layout.decoder_header v hi)))
  obtain ⟨r27,c28⟩ := c27.reg (j := 28) h.save 0 l.record.base (by
    exact (move_gpr s.pc _ .x0 (.gpr 21)).trans
      (congrArg (fun value => (State.writeReg64 _ .x0 value).advancePC) post.record)) rfl rfl
  obtain ⟨r28,c29⟩ := c28.reg (j := 29) h.save 2 2264 rfl rfl rfl
  obtain ⟨r29,c30⟩ := c29.reg (j := 30) h.save 2 l.output.base (by
    exact (add_gpr s.pc _ .x2 (.gpr 28) .x2).trans
      (congrArg (fun value => (State.writeReg64 _ .x2 (value+2264#64)).advancePC) post.work)) rfl rfl
  have r30 := c30.call (j := 31) h.save .decode (-16744) rfl rfl rfl
  have full := r23.append (r24.append (r25.append (r26.append (r27.append (r28.append (r29.append r30))))))
  simp only [invoke,update,putWord,State.setPC,State.setMem,State.writeReg64] at full ⊢
  exact full

end Discv5.OnAddNode.ARM64
