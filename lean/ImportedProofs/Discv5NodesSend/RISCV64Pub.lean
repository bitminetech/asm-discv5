import ImportedProofs.Discv5NodesSend.RISCV64Rounds

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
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

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))} {other v v' : Machine} {e f : Trace}
variable (a : Interface base r c initial) (b : Interface base r c' other)
    (same : Comparable c c' initial other)

include a b same in
theorem public_trace (run : Execution base c initial e v) (run' : Execution base c' other f v') : e = f := by
  have lout := decompose a run
  have rout := decompose b run'
  obtain ⟨_,_,_,p1⟩ := lout.walk.opened
  obtain ⟨_,_,_,p2⟩ := rout.walk.opened
  have front := opening_trace a b same p1 p2
  have middle := rounds_trace lout.walk rout.walk (lout.done.trans rout.done.symm)
  have last : e.last = f.last := by rw [lout.branch,rout.branch]
  have call : e.toReply = f.toReply := by rw [lout.call,rout.call]
  have post := lout.restore.trans ((local_trace (base := base) same).2.trans rout.restore.symm)
  obtain ⟨m,z,at1,entry1,run1,_⟩ := lout.reply
  obtain ⟨m',z',at2,entry2,run2,_⟩ := rout.reply
  have eq4 : Reply.RISCV64.Comparable (response r) (response r) c c' (replyCall m base l.scratch.base (atField l (response r).payload.length)) (replyCall m' base l.scratch.base (atField l (response r).payload.length)) := by
    have left := (a.replyStep at1).2.2.2.2.1
    have right := (b.replyStep at2).2.2.2.2.1
    refine ⟨rfl,same.choices,same.bind,?_,?_⟩
    · rw [left.pc,right.pc]
    · unfold stackPointer; rw [left.sp,right.sp]
  have tr4 := links.send.publicTrace p (childPC base .reply) l i k (response r) (response r) (loan l code) c c' _ _
    entry1 entry2 eq4 _ _ _ _ run1 run2
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨front,middle,last,call,tr4,post⟩

theorem termination (h : Interface base r c initial) :
    (∃ e v, Execution base c initial e v) ∧
    (∀ e v, Execution base c initial e v → Budget base r c initial e.steps) := by
  obtain ⟨f,w,run,bound⟩ := run_bounded h
  refine ⟨⟨f,w,run⟩,?_⟩
  intro e v other
  rw [public_trace h h ⟨⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ other run]
  exact bound

end Discv5.NodesSend.RISCV64
