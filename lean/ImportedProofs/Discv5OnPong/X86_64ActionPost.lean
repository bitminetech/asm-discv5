import ImportedProofs.Discv5OnPong.X86_64ActionEntry
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

theorem action_return {u : Cpu} {g : Action.X86_64.Grants} {ys} (entry : Action.X86_64.Entry g d.capacity u)
    (run : Action.X86_64.Completed u t ys) : Returned u t := by
  have abi := X86_64.discv5_action.equal.abi g d.capacity u t ys entry run
  obtain ⟨pc,live,sp,reg⟩ := abi
  exact ⟨pc,sp,live,⟨reg .rbx (by simp),reg .rbp (by simp),reg .r12 (by simp),reg .r13 (by simp),reg .r14 (by simp),reg .r15 (by simp)⟩,
    SendMessage.X86_64.action_fixed entry run⟩

theorem action_post {u : Cpu} {g : Action.X86_64.Grants} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .action) (sitePC initial.rip 57))
    (arg : ActionArgs l u) (data : Supplied l i d (byteView u.mem))
    (entry : Action.X86_64.Entry g d.capacity u)
    (run : Action.X86_64.Completed u t ys) :
    Pinned l code initial (sitePC initial.rip 57) t ∧
    (∀ q, borrow l code q → (byteView t.mem).read8 q = (byteView s.mem).read8 q) ∧
    ((t.regs.rax = (slot l d).base ∧ Reserved l d (byteView s.mem) (byteView t.mem)) ∨
      (t.regs.rax = 0 ∧ d.capacity - 24 - d.used < 80 ∧ Unchanged l (byteView s.mem) (byteView t.mem))) := by
  have ret := action_return entry run
  have result := X86_64.discv5_action.equal.reference g d.capacity u t ys entry run
  have safe (q : Address) (z : borrow l code q ∨ Reply.Data l q) : ¬ (Action.X86_64.stack u).Contains q :=
    fun h => (call.find_stack o h).1.separate o.envelope o.retire z
  have kind : Action.X86_64.kind u = 4#64 := arg.kind
  rw [Action.X86_64.Result,arg.capacity data,arg.used data,arg.bytes,kind] at result
  by_cases room : 80 ≤ d.capacity - 24 - d.used
  · rw [Action.reference_fits room] at result
    obtain ⟨value,count,written,frame⟩ := result
    rw [arg.output data] at value written
    rw [arg.count data] at count
    have same (q : Address) (hit : borrow l code q ∨ Reply.Data l q) (no : ¬ (SendMessage.queueUsed l).Contains q)
        (free : ¬ (slot l d).Contains q) : (byteView t.mem).read8 q = (byteView u.mem).read8 q := by
      apply frame q (safe q hit)
      rw [Action.X86_64.ResultBytes,arg.count data,arg.output data,arg.bytes]
      exact fun z => z.elim no free
    have keep (q : Address) (z : borrow l code q) : (byteView t.mem).read8 q = (byteView u.mem).read8 q := by
      have miss := fun h => o.envelope.apart q z (.inr (.inr h))
      exact same q (.inl z) (fun h => miss ((SendMessage.queue_used_region data.valid).2.2 q h))
        (fun h => miss ((slot_in data.valid room).1.2 q h))
    refine ⟨call.resume ret keep,fun q z => (keep q z).trans (call.setup q (.inl z)),.inl ⟨value,
      ⟨⟨room,by rw [← byteView_read64]; exact count,fun q z no free => (same q (.inr z) no free).trans (call.setup.same q z)⟩,written⟩⟩⟩
  · have small := Nat.lt_of_not_ge room
    rw [Action.reference_short small] at result
    obtain ⟨value,frame⟩ := result
    have keep : Setup l code (byteView u.mem) (byteView t.mem) :=
      fun q hit => (frame q (safe q hit))
    exact ⟨call.resume ret (fun q z => keep q (.inl z)),
      fun q z => (keep q (.inl z)).trans (call.setup q (.inl z)),
      .inr ⟨value,small,fun q z => (keep.same q z).trans (call.setup.same q z)⟩⟩

end Discv5.OnPong.X86_64
