import ImportedProofs.Discv5SendMessage.RISCV64Interface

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
open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)

variable {initial t : Machine} {c : Context p l i code}

theorem private_frame {es} (h : Invocation c initial) (run : Execution c initial es t) :
    (∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q) ∧
    (∀ q, Retained l q → (ramView p t).read8 q = (ramView p initial).read8 q) := by
  obtain ⟨s,_,start,_,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨u,_,finish,_,memory,_⟩ := return_segment h ready
  have same := (execution_unique run (start.append finish)).1
  subst u
  have o := h.origin
  have entry := o.entry
  have sp := o.sp
  have a := o.a
  have distinct := @o.distinct
  have frame : Changes (scope l code).protected (ramView p initial) (ramView p (pushState p initial c.base 13)) (localArea l).Contains := by
    unfold localArea Layout.own
    rw [a,sp]
    intro q h away
    have before := (prologue_frame entry 13 (by decide)).outside (p.physical q) (by
      rintro ⟨b,inside,same⟩
      exact away ((distinct q b h inside same).symm ▸ inside))
    exact congrArg (fun x => Option.getD x 0) before
  constructor
  · intro q hq
    have bytes : ramView p t = ramView p s := by
      unfold ramView view
      simp only [memory]
    rw [bytes]
    exact (ready.arrived.resident.kept.image q hq).trans
      (frame q (.inl hq) fun inside => o.sep q hq (.inl ((local_stack o.v).2 q inside)))
  · intro q hq
    have bytes : ramView p t = ramView p s := by
      unfold ramView view
      simp only [memory]
    rw [bytes]
    exact (ready.arrived.resident.kept.retained q hq).trans
      (frame q (.inr (.inr (.inr (.inl hq.1)))) fun inside =>
        o.v.stackScratch q ⟨(local_stack o.v).2 q inside,hq.1⟩)

theorem code_unchanged {es} (h : Invocation c initial) (run : Execution c initial es t) :
    ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q :=
  (private_frame h run).1

end Discv5.SendMessage.RISCV64
