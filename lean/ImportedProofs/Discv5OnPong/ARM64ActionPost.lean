import ImportedProofs.Discv5OnPong.ARM64ActionEntry
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem action_return {u : State} {ys} (entry : Action.ARM64.Entry d.capacity u)
    (run : Action.ARM64.Completed u t ys) : Returned u t := by
  have abi := ARM64.discv5_action.equal.abi d.capacity u t ys entry run
  obtain ⟨pc,live,sp,reg⟩ := abi
  refine ⟨pc,sp,live,?_,SendMessage.ARM64.action_fixed entry run⟩
  intro r lo hi
  exact reg r (by intro eq; subst r; revert lo; decide) (by intro eq; subst r; revert lo; decide) (by intro eq; subst r; revert lo; decide) (by intro eq; subst r; revert lo; decide)

theorem action_post {u : State} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .action) (sitePC initial.pc 55))
    (arg : ActionArgs l u) (data : Supplied l i d u.mem)
    (entry : Action.ARM64.Entry d.capacity u)
    (run : Action.ARM64.Completed u t ys) :
    Pinned l code initial (sitePC initial.pc 55) t ∧
    (∀ q, borrow l code q → t.mem.read8 q = s.mem.read8 q) ∧
    ((t.readReg64 .x0 = (slot l d).base ∧ Reserved l d s.mem t.mem) ∨
      (t.readReg64 .x0 = 0 ∧ d.capacity - 24 - d.used < 80 ∧ Unchanged l s.mem t.mem)) := by
  have ret := action_return entry run
  have result := ARM64.discv5_action.equal.reference d.capacity u t ys entry run
  have safe (q : Address) (z : borrow l code q ∨ Reply.Data l q) : ¬ (Action.ARM64.frame u).Contains q :=
    fun h => (call.find_stack o h).separate o.envelope o.retire z
  have kind : Action.ARM64.kind u = 4#64 := arg.kind
  rw [Action.ARM64.Result,arg.capacity data,arg.used data,arg.bytes,kind] at result
  by_cases room : 80 ≤ d.capacity - 24 - d.used
  · rw [Action.reference_fits room] at result
    obtain ⟨value,count,written,frame⟩ := result
    rw [arg.output data] at value written
    rw [arg.count data] at count
    have same (q : Address) (hit : borrow l code q ∨ Reply.Data l q) (no : ¬ (SendMessage.queueUsed l).Contains q)
        (free : ¬ (slot l d).Contains q) : t.mem.read8 q = u.mem.read8 q := by
      apply Crypto.ARM64.Imported.read8_of_cell
      apply frame q (safe q hit)
      rw [Action.ARM64.WrittenByAppend,arg.count data,arg.output data,arg.bytes]
      exact fun z => z.elim no free
    have keep (q : Address) (z : borrow l code q) : t.mem.read8 q = u.mem.read8 q := by
      have miss := fun h => o.envelope.apart q z (.inr (.inr h))
      exact same q (.inl z) (fun h => miss ((SendMessage.queue_used_region data.valid).2.2 q h))
        (fun h => miss ((slot_in data.valid room).1.2 q h))
    refine ⟨call.resume ret keep,fun q z => (keep q z).trans (call.setup q (.inl z)),.inl ⟨value,
      ⟨⟨room,count,fun q z no free => (same q (.inr z) no free).trans (call.setup.same q z)⟩,written⟩⟩⟩
  · have small := Nat.lt_of_not_ge room
    rw [Action.reference_short small] at result
    obtain ⟨value,frame⟩ := result
    have keep : Setup l code u.mem t.mem :=
      fun q hit => Crypto.ARM64.Imported.read8_of_cell q (frame q (safe q hit))
    exact ⟨call.resume ret (fun q z => keep q (.inl z)),
      fun q z => (keep q (.inl z)).trans (call.setup q (.inl z)),
      .inr ⟨value,small,fun q z => (keep.same q z).trans (call.setup.same q z)⟩⟩

end Discv5.OnPong.ARM64
