import ImportedProofs.Discv5SendMessage.X86_64QueueEntry

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.X86_64
variable {base : Address} {child : Cpu} {r m : Arm64.Memory}

theorem execute_queue {g} (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (udp : i.destination.wellFormed) (input : AtEncoder l i r m)
    (encoded : Dispatch l i m (byteView s.mem) 0)
    (call : FieldCall s child l .send base 79 code) (args : SendArgs child l)
    (df : s.flags.df = false) (host : QueueHost l code g child) :
    SendPacket.X86_64.Entry g i.capacity child ∧
    ∃ t trace, SendPacket.X86_64.Completed child t trace ∧ trace.length ≤ 2740 ∧
      Resumed l s t base 79 ∧ Functional l i r (byteView t.mem) ∧
      Preserved l code (byteView s.mem) (byteView t.mem) ∧
      SendPacket.X86_64.Result child t i.destination i.padding (wire i (material i)) := by
  obtain ⟨same,kept⟩ := call_stack v sep call.memory
  have after := encoded.extend v same
  have ok := after.ready rfl
  have ptr := call.sp
  have q := queue_args v udp after.queue ok args.1 args.2
  have entry := queue_entry v sep a call args ok q df host
  have sub := queue_stack v a ptr
  have free (b) (h : l.stateArea.Contains b ∨ l.scratch.Contains b ∨ l.actions.Contains b) :
      ¬LocalWrite child b := fun w => send_stack_away v (sub b w).1 h
  obtain ⟨t,trace,run,bound,_,result,live,pc,sp,reg⟩ :=
    invoke_queue v q ok (fun b h => free b (.inr (.inr h))) entry
  have preserve {area : Crypto.Baseline.Region} (valid : area.Valid)
      (_held : ∀ b, area.Contains b → (scope l code).protected b)
      (frames : ∀ b, area.Contains b → ¬l.frame.stack.Contains b)
      (actions : ∀ b, area.Contains b → ¬l.actions.Contains b) :
      SameBytes (byteView child.mem) (byteView t.mem) area := by
    apply queue_keeps v q ok valid _ _ result
    · exact fun b h w => frames b h (sub b w).1
    · exact fun b c h w eq => actions b h (eq.symm ▸ w)
  have saved := Layout.saved_stack v
  have all : Preserved l code (byteView child.mem) (byteView t.mem) := by
    refine ⟨preserve saved.1 (fun b h => .inr (.inl (saved.2 b h)))
      (fun b h st => Layout.saved_child v b ⟨h,st⟩)
      (fun b h w => v.stackActions b ⟨saved.2 b h,w⟩),?_,
      fun b h => (preserve v.scratch.1 (fun _ z => .inr (.inr (.inr (.inl z))))
        (fun u z st => v.stackScratch u ⟨(Layout.frame_stack v).2 u st,z⟩)
        (fun u z w => v.scratchActions u ⟨z,w⟩)).byte b h.1⟩
    intro b h
    have one : (Crypto.Baseline.Region.mk b 1).Valid := by
      change b.toNat + 1 ≤ 2^64
      exact b.isLt
    have atByte (u : Address) (inside : (Crypto.Baseline.Region.mk b 1).Contains u) : code u := by
      have eq : u = b := BitVec.eq_of_toNat_eq (by simp only [Crypto.Baseline.Region.Contains] at inside; omega)
      exact eq.symm ▸ h
    exact (preserve one (fun u z => .inl (atByte u z))
      (fun u z st => (sep.text u (atByte u z)).1 ((Layout.frame_stack v).2 u st))
      (fun u z w => sep u (atByte u z) (.inr (.inr (.inr w))))).byte b
        (by simp [Crypto.Baseline.Region.Contains])
  refine ⟨entry,t,trace,run,bound,?_,send_result v input after q free result,kept.trans all,result⟩
  have top : t.regs.rsp = (spillsArea l).base := by
    rw [sp,ptr,← child_sp a]
    exact BitVec.sub_add_cancel _ _
  exact ⟨pc.trans call.link,live,⟨(reg .r15 (by simp)).trans call.work,
    (reg .rbx (by simp)).trans call.peer,
    (reg .rbp (by simp)).trans call.endpoint,
    (reg .r14 (by simp)).trans call.state,
    (reg .r13 (by simp)).trans call.head,
    top⟩,(reg .r12 (by simp)).trans call.slot,(reg .r12 (by simp)).trans call.probe⟩

end Discv5.SendMessage.X86_64
