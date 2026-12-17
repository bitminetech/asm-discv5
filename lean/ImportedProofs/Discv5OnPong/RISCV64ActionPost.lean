import ImportedProofs.Discv5OnPong.RISCV64ActionEntry
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem action_return {u : Machine} {ys} (entry : Action.RISCV64.Entry p d.capacity u (childPC base .action))
    (run : Action.RISCV64.Completed (childPC base .action) u t ys) : Returned u t := by
  have abi := RISCV64.discv5_action.equal.abi p d.capacity u (childPC base .action) t ys entry run
  obtain ⟨pc,sp,saved,keep⟩ := abi
  exact ⟨pc,sp,saved,Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)⟩

theorem action_post {u : Machine} {ys} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .action) (sitePC base 62))
    (arg : ActionArgs l u) (data : Supplied l i d (ramView p u))
    (entry : Action.RISCV64.Entry p d.capacity u (childPC base .action))
    (run : Action.RISCV64.Completed (childPC base .action) u t ys) :
    Pinned p base l code initial (sitePC base 62) t ∧
    (∀ q, borrow l code q → (ramView p t).read8 q = (ramView p s).read8 q) ∧
    ((t.regs.get? .x10 = some (slot l d).base ∧ Reserved l d (ramView p s) (ramView p t)) ∨
      (t.regs.get? .x10 = some 0 ∧ d.capacity - 24 - d.used < 80 ∧ Unchanged l (ramView p s) (ramView p t))) := by
  have ret := action_return entry run
  have result := RISCV64.discv5_action.equal.reference p d.capacity u (childPC base .action) t ys entry run
  have area (q : Address) (z : borrow l code q ∨ Reply.Data l q) : footprint l code q :=
    z.elim (fun h => (o.envelope.held h).1) (fun h => (o.envelope.data h).1)
  have safe (q : Address) (z : borrow l code q ∨ Reply.Data l q) : ¬ Action.RISCV64.OwnStack p u (p.physical q) := by
    rintro ⟨b,stack,loc⟩
    have below := call.find_stack o stack
    have e := o.linear.unique _ _ (area q z) (below.area o.envelope o.retire) loc.symm
    subst b
    exact below.separate o.envelope o.retire z
  have kind : Action.RISCV64.argKind u = 4#64 := by rw [Action.RISCV64.argKind,arg.kind]; rfl
  rw [Action.RISCV64.Result,arg.capacity data,arg.used data,arg.bytes,kind] at result
  by_cases room : 80 ≤ d.capacity - 24 - d.used
  · rw [Action.reference_fits room] at result
    obtain ⟨value,count,written,frame⟩ := result
    rw [arg.output data] at value written
    rw [Action.RISCV64.readWord,← view_word,arg.count data] at count
    have same (q : Address) (hit : borrow l code q ∨ Reply.Data l q) (no : ¬ (SendMessage.queueUsed l).Contains q)
        (free : ¬ (slot l d).Contains q) : (ramView p t).read8 q = (ramView p u).read8 q := by
      apply congrArg (fun v => Option.getD v 0) (frame _ (safe q hit) ?_)
      rintro ⟨b,inside,loc⟩
      rw [Action.RISCV64.outputRegion,arg.count data,arg.output data,arg.bytes] at inside
      have h : l.actions.Contains b :=
        inside.elim (fun z => (SendMessage.queue_used_region data.valid).2.2 b z)
          (fun z => (slot_in data.valid room).1.2 b z)
      have e := o.linear.unique _ _ (area q hit) (o.envelope.data (.inr (.inr h))).1 loc.symm
      subst b
      exact inside.elim no free
    have keep (q : Address) (z : borrow l code q) : (ramView p t).read8 q = (ramView p u).read8 q := by
      have miss := fun h => o.envelope.apart q z (.inr (.inr h))
      exact same q (.inl z) (fun h => miss ((SendMessage.queue_used_region data.valid).2.2 q h))
        (fun h => miss ((slot_in data.valid room).1.2 q h))
    refine ⟨call.resume ret keep,fun q z => (keep q z).trans (call.setup q (.inl z)),.inl ⟨value,
      ⟨⟨room,count,fun q z no free => (same q (.inr z) no free).trans (call.setup.same q z)⟩,written⟩⟩⟩
  · have small := Nat.lt_of_not_ge room
    rw [Action.reference_short small] at result
    obtain ⟨value,frame⟩ := result
    have keep : Setup l code (ramView p u) (ramView p t) :=
      fun q hit => congrArg (fun v => Option.getD v 0) (frame _ (safe q hit))
    exact ⟨call.resume ret (fun q z => keep q (.inl z)),
      fun q z => (keep q (.inl z)).trans (call.setup q (.inl z)),
      .inr ⟨value,small,fun q z => (keep.same q z).trans (call.setup.same q z)⟩⟩

end Discv5.OnPong.RISCV64
