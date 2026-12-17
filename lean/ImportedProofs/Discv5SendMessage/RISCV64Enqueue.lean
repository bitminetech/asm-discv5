import ImportedProofs.Discv5SendMessage.RISCV64QueueEntry

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.RISCV64
variable {base : Address} {child : Machine} {r m : Arm64.Memory}

theorem execute_queue (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    (udp : i.destination.wellFormed) (input : AtEncoder l i r m)
    (encoded : Dispatch l i m (ramView p s) 0)
    (call : FieldCall p s child l .send base 97 code) (args : SendArgs child l)
    (host : QueueHost l code p (childPC base .send) child) :
    SendPacket.RISCV64.Entry p i.capacity child (childPC base .send) ∧
    ∃ t trace, SendPacket.RISCV64.Completed (childPC base .send) child t trace ∧ trace.length ≤ 18000 ∧
      Resumed l s t base 97 ∧ Functional l i r (ramView p t) ∧
      Preserved l code (ramView p s) (ramView p t) ∧
      SendPacket.RISCV64.Result p child t i.destination i.padding (wire i (material i)) := by
  obtain ⟨same,kept⟩ := call_stack v sep call.memory
  have after := encoded.extend v same
  have ok := after.ready rfl
  have work : Action.RISCV64.argScratch child = l.scratch.base := by
    unfold Action.RISCV64.argScratch
    rw [args.1]
    rfl
  have dest : targetPointer child = l.endpoint.base := by unfold targetPointer; rw [args.2]; rfl
  have ptr : stackPointer child = l.childSP := by unfold stackPointer; rw [call.sp]; rfl
  have ret : link child = sitePC base 97 := by unfold link; rw [call.link]; rfl
  have q := queue_args v udp after.queue ok work dest
  have entry := queue_entry v sep a call args ok q host
  have sub := queue_stack v a ptr
  have holds (b) (h : l.stateArea.Contains b ∨ l.scratch.Contains b ∨ l.actions.Contains b) :
      (scope l code).protected b := .inr (.inr h)
  have free (b) (h : l.stateArea.Contains b ∨ l.scratch.Contains b ∨ l.actions.Contains b) :
      ¬privatePhysical p child (p.physical b) := by
    rintro ⟨u,inside,eq⟩
    have st := (sub u inside).1
    have distinct := host.unique b u (holds b h) (.inl ((Layout.frame_stack v).2 u st)) eq.symm
    exact send_stack_away v st (distinct ▸ h)
  have unique (b c) (h : l.stateArea.Contains b ∨ l.scratch.Contains b ∨ l.actions.Contains b)
      (w : l.actions.Contains c) := host.unique b c (holds b h) (.inr (.inr (.inr w)))
  obtain ⟨t,trace,run,bound,_,result,pc,sp,reg⟩ :=
    invoke_queue v q ok (fun b h => free b (.inr (.inr h)))
      (fun b c h => unique b c (.inr (.inr h))) entry
  have preserve {area : Crypto.Baseline.Region} (valid : area.Valid)
      (held : ∀ b, area.Contains b → (scope l code).protected b)
      (frames : ∀ b, area.Contains b → ¬l.frame.stack.Contains b)
      (actions : ∀ b, area.Contains b → ¬l.actions.Contains b) :
      SameBytes (ramView p child) (ramView p t) area := by
    apply queue_keeps v q ok valid _ _ result
    · rintro b h ⟨u,w,eq⟩
      have st := (sub u w).1
      have same := host.unique b u (held b h) (.inl ((Layout.frame_stack v).2 u st)) eq.symm
      exact frames b h (same.symm ▸ st)
    · intro b c h w eq
      have same := host.unique b c (held b h) (.inr (.inr (.inr w))) eq
      exact actions b h (same.symm ▸ w)
  have saved := Layout.saved_stack v
  have all : Preserved l code (ramView p child) (ramView p t) := by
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
  refine ⟨entry,t,trace,run,bound,?_,send_result v input after q free unique result,kept.trans all,result⟩

  exact ⟨pc.trans (congrArg some ret),⟨(reg 11 (by decide)).trans call.work,
    (reg 2 (by decide)).trans call.peer,
    (reg 3 (by decide)).trans call.endpoint,
    (reg 6 (by decide)).trans call.state,
    (reg 5 (by decide)).trans call.head,
    sp.trans call.sp⟩,(reg 4 (by decide)).trans call.slot,(reg 7 (by decide)).trans call.probe⟩

end Discv5.SendMessage.RISCV64
