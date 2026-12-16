import Proofs.Discv5NodesRecordARM64CopyRun
import Proofs.Discv5NodesRecordCapacity

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation offset_in read32_agrees stack)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def invokeTrace (l : Layout) (base : Address) : List Access :=
  [mark base 41,mark base 42,mark base 43,⟨sitePC base 44,none,some (l.decoder.base,8)⟩,
   mark base 45,mark base 46,mark base 47,mark base 48]

def invoke (l : Layout) (base : Address) (s : State) :=
  let a := (s.writeReg64 .x1 13536).writeReg64 .x1 l.decoder.base
  let b := (a.writeReg64 (.gpr 9) 10240).writeReg64 .x0 l.record.base
  let c := (b.writeReg64 .x2 2264).writeReg64 .x2 l.output.base
  let d := c.writeReg64 .lr (sitePC base 49)
  (d.setMem (s.mem.write64 l.decoder.base 10240)).setPC (childPC base .decode)

variable {l : Layout} {d : Descriptor l} {s t : State}

theorem CopyResume.cursor (post : CopyResume d s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace) : Cursor s 41 t := by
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
      change 4*i.val+j < 476
      have := i.isLt
      omega
    exact (post.frame _ (fun hit => text _ inside ((Layout.record_inside v).2 _ hit))).trans
      (spilled_cells h.save (opposite h.save.stackSeparate _ inside))

theorem invoke_run (post : CopyResume d s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace)
    (write : s.mem.canWrite l.workspace.base l.workspace.size = true) :
    Replay s.pc (continuation s) t (invokeTrace l s.pc) (invoke l s.pc t) := by
  have c41 := post.cursor v h text
  obtain ⟨r41,c42⟩ := c41.reg (j := 42) h.save 1 13536 rfl rfl rfl
  obtain ⟨r42,c43⟩ := c42.reg (j := 43) h.save 1 l.decoder.base (by
    refine (add_gpr s.pc _ .x1 (.gpr 28) .x1).trans ?_
    exact congrArg (fun x => ((update t 1 13536 (sitePC s.pc 42)).writeReg64 .x1
      (x+13536#64)).advancePC) post.work) rfl rfl
  obtain ⟨r43,c44⟩ := c43.reg (j := 44) h.save 9 10240 rfl rfl rfl
  have grant : t.mem.canWrite l.decoder.base 8 = true := by
    rw [Memory.canWrite,same_grant post.perm]
    exact subgrant (off := 13536) write (by have := v.workspaceRoom; omega)
  obtain ⟨r44,c45⟩ := c44.store (j := 45) h.save 9 1 0 l.decoder.base 10240
    (BitVec.add_zero _) rfl rfl rfl grant
    (fun i hi hit => text _ hit ((Layout.decoder_inside v).2 _ (Layout.decoder_header v hi)))
  obtain ⟨r45,c46⟩ := c45.reg (j := 46) h.save 0 l.record.base (by
    exact (move_gpr s.pc _ .x0 (.gpr 22)).trans
      (congrArg (fun value => (State.writeReg64 _ .x0 value).advancePC) post.record)) rfl rfl
  obtain ⟨r46,c47⟩ := c46.reg (j := 47) h.save 2 2264 rfl rfl rfl
  obtain ⟨r47,c48⟩ := c47.reg (j := 48) h.save 2 l.output.base (by
    exact (add_gpr s.pc _ .x2 (.gpr 28) .x2).trans
      (congrArg (fun value => (State.writeReg64 _ .x2 (value+2264#64)).advancePC) post.work)) rfl rfl
  have r48 := c48.call (j := 49) h.save .decode (-14128) rfl rfl rfl
  have full := r41.append (r42.append (r43.append (r44.append (r45.append (r46.append (r47.append r48))))))
  simp only [invoke,update,putWord,State.setPC,State.setMem,State.writeReg64] at full ⊢
  exact full

end Discv5.NodesRecord.ARM64
