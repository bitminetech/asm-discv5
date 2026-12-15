import Proofs.Discv5ShellReceiveMacOSX86BindingAccess

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSend.X86_64.Linux (patch_readN patch_writeN)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api a : Val} {i : Image UInt8} {s t : Cpu} {xs : List Access}

def Handoff (base stop binder api : Val) (i : Image UInt8)
    (s : Cpu) (xs : List Access) (t : Cpu) : Prop :=
  ∃ w, LinkedRun base stop s xs w ∧ BinderEntry base binder i w ∧
    t = binderReturn base api i w

theorem Resolve.handoff (h : Resolve base binder api i s xs t)
    (member : i ∈ intelImages) : Handoff base stop binder api i s xs t := by
  obtain ⟨w,run,_,last⟩ := h
  exact ⟨w,run.block member,last⟩

theorem Handoff.commute (h : Handoff base stop binder api i s xs t)
    (code : ∀ o ∈ xs, Independent a o) (slot : WordApart (rebaseAddress base i.pointerSlot) a)
    (index : WordApart (t.regs.rsp-8) a) (cookie : WordApart (t.regs.rsp-16) a) (byte : BitVec 8) :
    Handoff base stop binder api i (patch s a byte) xs (patch t a byte) := by
  obtain ⟨w,run,entry,rfl⟩ := h
  change WordApart (w.regs.rsp + 16 - 16) a at cookie
  rw [BitVec.add_sub_cancel] at cookie
  have pos : w.regs.rsp + 16 - 8 = w.regs.rsp + 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change WordApart (w.regs.rsp + 16 - 8) a at index
  rw [pos] at index
  refine ⟨_,LinkedRun.commute run byte code,⟨entry.executing,entry.live,?_,?_⟩,?_⟩
  · exact (patch_readN _ _ _ byte 8 cookie).trans entry.cookie
  · exact (patch_readN _ _ _ byte 8 index).trans entry.index
  · simp only [patch,binderReturn,resolveSlot,Mem.writeSize,Size.bytes,
      patch_writeN _ _ _ api byte 8 slot]

theorem FirstUse.handoff (h : FirstUse base binder i s)
    (safe : FirstApart base s.regs.rsp i a) (api stop : Val) (byte : BitVec 8) :
    let xs := firstTrace base s.regs.rsp i
    let t := boundState base api i s
    Handoff base stop binder api i s xs t ∧
      Handoff base stop binder api i (patch s a byte) xs (patch t a byte) ∧
      t.mem.read a = s.mem.read a := by
  have run := (first_use h api).1.handoff (stop := stop) h.mapping.member
  have sp : (boundState base api i s).regs.rsp = s.regs.rsp := by simp only [boundState]
  refine ⟨run,run.commute safe.safe safe.slot ?_ ?_ byte,
    bound_outside (base := base) (i := i) (u := s) api ⟨safe.slot,safe.cookie,safe.index⟩⟩
  · rw [sp]
    exact safe.index
  · rw [sp]
    exact safe.cookie

end Binding

end Discv5.ShellReceive.MacOS.X86_64
