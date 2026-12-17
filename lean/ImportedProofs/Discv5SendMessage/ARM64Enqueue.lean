import ImportedProofs.Discv5SendMessage.ARM64QueueEntry

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.ARM64
variable {base : Address} {child : State} {r m : Arm64.Memory}

theorem execute_queue (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (udp : i.destination.wellFormed) (input : AtEncoder l i r m)
    (encoded : Dispatch l i m s.mem 0)
    (call : FieldCall s child l .send base 85 code) (args : SendArgs child l)
    (host : QueueHost l code child) :
    SendPacket.ARM64.Entry i.capacity child ∧
    ∃ t trace, SendPacket.ARM64.Completed child t trace ∧ trace.length ≤ SendPacket.ARM64.executionBound child ∧
      Resumed l s t base 85 ∧ Functional l i r t.mem ∧
      Preserved l code s.mem t.mem ∧
      SendPacket.ARM64.Result child t i.destination i.padding (wire i (material i)) := by
  obtain ⟨same,kept⟩ := call_stack v sep call.memory
  have after := encoded.extend v same
  have ok := after.ready rfl
  have ptr := call.sp
  have q := queue_args v udp after.queue ok args.1 args.2
  have entry := queue_entry v sep a call args ok q host
  have sub := queue_stack v a ptr
  have free (b) (h : l.stateArea.Contains b ∨ l.scratch.Contains b ∨ l.actions.Contains b) :
      ¬LocalWrite child b := fun w => send_stack_away v (sub b w).1 h
  obtain ⟨t,trace,run,bound,_,result,live,pc,sp,reg⟩ :=
    invoke_queue v q ok (fun b h => free b (.inr (.inr h))) entry
  have preserve {area : Crypto.Baseline.Region} (valid : area.Valid)
      (_held : ∀ b, area.Contains b → (scope l code).protected b)
      (frames : ∀ b, area.Contains b → ¬l.frame.stack.Contains b)
      (actions : ∀ b, area.Contains b → ¬l.actions.Contains b) :
      SameBytes child.mem t.mem area := by
    apply queue_keeps v q ok valid _ _ result
    · exact fun b h w => frames b h (sub b w).1
    · exact fun b c h w eq => actions b h (eq.symm ▸ w)
  have saved := Layout.saved_stack v
  have all : Preserved l code child.mem t.mem := by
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

  exact ⟨pc.trans call.link,live,⟨(reg 28 (by decide) (by decide)).trans call.work,
    (reg 19 (by decide) (by decide)).trans call.peer,
    (reg 20 (by decide) (by decide)).trans call.endpoint,
    (reg 23 (by decide) (by decide)).trans call.state,
    (reg 22 (by decide) (by decide)).trans call.head,
    sp.trans call.sp⟩,(reg 21 (by decide) (by decide)).trans call.slot,(reg 24 (by decide) (by decide)).trans call.probe⟩

end Discv5.SendMessage.ARM64
