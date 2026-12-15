import Proofs.Discv5ShellReceiveMacOSArm64SpillOverlay
import Proofs.Discv5ShellReceiveMacOSArm64FreeSave
import Proofs.Discv5ShellReceiveMacOSArm64HandlerEdits

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Cleanup (freeArgs)
open Discv5.ShellNow.ARM64.System (Loaded)

theorem edited_state (s : State) (edits : ByteEdits) :
    changeBytes edits s = {s with mem := Binding.overlay edits s.mem} := by
  induction edits generalizing s with
  | nil => rfl
  | cons w ws ih => exact ih (patch s w.1 w.2)

theorem LoadedAt.image (h : LoadedAt c s l) (a : LoadArea watch c)
    (code : Loaded Linked.words c.base s.mem) :
    Loaded Linked.words c.base (changeBytes l.writes s).mem := by
  refine ByteEdits.preserve (P := fun t : State => Loaded Linked.words c.base t.mem) code ?_
  intro v prev w hw i
  have eq := patch_image_word (s := v) w.2 (a.code _ (h.support w hw) i)
  exact ⟨(prev i).1,eq.1.trans (prev i).2.1,eq.2.trans (prev i).2.2⟩

theorem save_step (image : Loaded Linked.words c.base s.mem) (live : s.status = .Running)
    (away : ∀ i : Slot, sitePC c.base i.val ≠ c.stop) (pc : s.pc = sitePC c.base 226)
    (align : s.spAligned = true) (scratch : Cleanup.Scratch c s.mem s.sp) :
    Segment c.base c.stop s [observe callbackSave s] (savedCallback s) := by
  have fdSlot : s.mem.canWrite (s.sp - 16#64) 8 = true := by
    have grant := Discv5.Action.ARM64.slice_write _ _ _ 0 8 scratch.write (by decide)
    simpa using grant
  have returnSlot : s.mem.canWrite (s.sp - 16#64 + 8) 8 = true :=
    Discv5.Action.ARM64.slice_write _ _ _ 8 8 scratch.write (by decide)
  have first := linked_step image live (pc ▸ away ⟨226,by decide⟩) ⟨226,by decide⟩ pc
    (show decode Linked.words[226] = some callbackSave by decide +kernel)
  have effect : (linkedProgram c.base).evalInst callbackSave s = savedCallback s := by
    change (if !s.spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canWrite (s.sp + (-16#64)) 8 &&
        s.mem.canWrite (s.sp + (-16#64) + 8) 8) then _ else _) = _
    rw [← BitVec.sub_eq_add_neg,fdSlot,returnSlot]
    simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false]
    change ((Discv5.Bucket.ARM64.savePair s (s.sp + (-16#64)) (.gpr 10) .lr).writeReg64
      .sp (s.sp + (-16#64))).advancePC = _
    rw [← BitVec.sub_eq_add_neg];rfl
  rw [effect] at first
  exact first

theorem saved_overlay (s : State) (edits : ByteEdits) :
    savedCallback (changeBytes edits s) =
      changeBytes (Binding.trim s.sp edits) (savedCallback s) := by
  rw [edited_state,edited_state]
  have eq := Binding.spill_overlay edits s.mem s.sp (s.readReg64 (.gpr 10)) (s.readReg64 .lr)
  simp only [savedCallback,Discv5.Bucket.ARM64.savePair,State.advancePC,State.writeReg64,
    State.setMem,State.readReg64,Cleanup.spills] at eq ⊢
  rw [show 16#64 = (16 : Address) from rfl,eq]

/-- Loader scratch follows the current callback stack. The original
receive frame continues to supply the queue descriptor and bitmap. -/
def callbackContext (c : Context) (top : Address) := { c with sp := top }

theorem callback_entry_at (e : Cleanup.Entry c s) (top : Address) :
    Cleanup.Entry (callbackContext c top) s :=
  ⟨e.image,e.imports,e.slide,e.outside,e.live⟩

theorem free_lead {top : Address} (e : Cleanup.Entry c s) (pc : s.pc = sitePC c.base 226)
    (access : Access c s.mem) (aligned : s.spAligned = true) (space : Cleanup.Scratch c s.mem s.sp)
    (pos : s.sp = top) (h : LoadedAt (callbackContext c top) s l) (a : LoadArea watch (callbackContext c top)) :
    ∃ xs, xs.length = 2 ∧ (∀ o ∈ xs, SafeAccess watch o) ∧ LinkedRun c.base c.stop (changeBytes l.writes s) xs
      (changeBytes (l.trimmed (callbackContext c top)).writes (freeArgs s)) := by
  have physical : Cleanup.Scratch c (changeBytes l.writes s).mem (changeBytes l.writes s).sp := by
    rw [edited_state]
    exact space.keep (loader_changes h.support s.mem)
  have push := save_step (c := c) (h.image a e.image) (by rw [edited_state];exact e.live)
    e.outside (by rw [edited_state];exact pc) (by rw [edited_state];exact aligned) physical
  rw [saved_overlay,pos] at push
  obtain ⟨_,after,next,_,_⟩ := Cleanup.push_pair e pc access aligned space
  have mov := after.step next callbackFreeArg (by decide) (by decide +kernel)
  have move : (linkedProgram c.base).evalInst callbackFreeArg (savedCallback s) = freeArgs s :=
    Discv5.Action.ARM64.move_gpr c.base (savedCallback s) .x0 (.gpr 9)
  rw [move] at mov
  have last := LinkedRun.changes mov.block (edits := (l.trimmed (callbackContext c top)).writes) (by
    intro w m o ho
    rw [List.mem_singleton] at ho
    rw [ho]
    exact ⟨by change Apart w.1 (savedCallback s).pc 4; rw [next]; exact a.code _ ((h.trimmed a).support w m) ⟨227,by decide⟩,by simp [observe,callbackFreeArg],
      by simp [observe,callbackFreeArg]⟩)
  refine ⟨_,rfl,?_,push.block.append last⟩
  intro o ho d hd
  rcases List.mem_append.mp ho with first | second
  · obtain rfl := List.mem_singleton.mp first
    rw [edited_state]
    change Independent d ⟨s.pc,none,some (s.sp+(-16#64),16)⟩
    rw [pc,pos,← BitVec.sub_eq_add_neg]
    refine ⟨a.guardCode _ hd ⟨226,by decide⟩,by simp,?_⟩
    intro p n eq
    cases eq
    exact (a.routes.ordinary _ hd _ Cleanup.freeSite.member).parcel
  obtain rfl := List.mem_singleton.mp second
  change Independent d ⟨(savedCallback s).pc,none,none⟩
  rw [next]
  exact ⟨a.guardCode _ hd ⟨227,by decide⟩,by simp,by simp⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
