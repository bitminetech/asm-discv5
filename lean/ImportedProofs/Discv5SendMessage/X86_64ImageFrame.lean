import ImportedProofs.Discv5SendMessage.X86_64Interface

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}
open Discv5.NodeAdd.X86_64 (Access)

variable {initial t : Cpu} {c : Context l i code}

theorem private_frame {es} (h : Invocation c initial) (run : Execution c initial es t) :
    (∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q) ∧
    (∀ q, Retained l q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q) := by
  obtain ⟨s,_,start,_,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨u,_,finish,_,memory,_⟩ := return_segment h ready
  have same := (execution_unique run (start.append finish)).1
  subst u
  have o := h.origin
  have entry := o.entry
  have sp := o.sp
  have a := o.a
  have frame : Changes (scope l code).protected (byteView initial.mem) (byteView (frameState initial).mem) (localArea l).Contains := by
    unfold localArea Layout.own
    rw [a,sp]
    intro q _ away
    exact spills_outside entry 6 (by decide) away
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
    ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q :=
  (private_frame h run).1

end Discv5.SendMessage.X86_64
