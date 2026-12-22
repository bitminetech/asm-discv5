import ImportedProofs.Discv5SendMessage.ARM64Interface

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}
open Discv5.Bucket.ARM64 (pushed stack Access)
open Discv5.Bucket.ARM64 (savedBytes saved_length)

variable {initial t : State} {c : Context l i code}

theorem code_permissions {es} (h : Invocation c initial) (run : Execution c initial es t) :
    ∀ q, code q → t.mem.perm q = initial.mem.perm q := by
  obtain ⟨s,_,start,_,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨u,_,finish,_,memory,_⟩ := return_segment h ready
  have same := (execution_unique run (start.append finish)).1
  subst u
  rw [memory]
  exact ready.arrived.resident.perm

theorem private_frame {es} (h : Invocation c initial) (run : Execution c initial es t) :
    (∀ q, code q → t.mem.read8 q = initial.mem.read8 q) ∧
    (∀ q, Retained l q → t.mem.read8 q = initial.mem.read8 q) := by
  obtain ⟨s,_,start,_,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨u,_,finish,_,memory,_⟩ := return_segment h ready
  have same := (execution_unique run (start.append finish)).1
  subst u
  have o := h.origin
  have entry := o.entry
  have sp := o.sp
  have a := o.a
  have frame : Changes (scope l code).protected initial.mem (pushed initial 6).mem (localArea l).Contains := by
    unfold localArea Layout.own
    rw [a,sp]
    intro q _ away
    apply Crypto.ARM64.Imported.read8_of_cell
    exact stack_prefix_outside (bytes := savedBytes initial 6) entry (by rw [saved_length]) away
  constructor
  · intro q hq
    rw [memory]
    exact (ready.arrived.resident.kept.image q hq).trans
      (frame q (.inl hq) fun inside => o.sep q hq (.inl ((local_stack o.v).2 q inside)))
  · intro q hq
    rw [memory]
    exact (ready.arrived.resident.kept.retained q hq).trans
      (frame q (.inr (.inr (.inr (.inl hq.1)))) fun inside =>
        o.v.stackScratch q ⟨(local_stack o.v).2 q inside,hq.1⟩)

theorem code_unchanged {es} (h : Invocation c initial) (run : Execution c initial es t) :
    ∀ q, code q → t.mem.read8 q = initial.mem.read8 q :=
  (private_frame h run).1

end Discv5.SendMessage.ARM64
