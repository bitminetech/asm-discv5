import ImportedProofs.Discv5NodesSend.X86_64Rounds

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth auth' : MsgFinish.X86_64.Authority}

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))} {other v v' : Cpu} {e f : Trace}
variable (a : Interface auth r c initial) (b : Interface auth' r c' other)
    (same : Comparable c c' initial other)

include a b same in
theorem public_trace (run : Execution c initial e v) (run' : Execution c' other f v') : e = f := by
  have lout := decompose a run
  have rout := decompose b run'
  obtain ⟨_,_,_,p1⟩ := lout.walk.opened
  obtain ⟨_,_,_,p2⟩ := rout.walk.opened
  have front := opening_trace a b same p1 p2
  have middle := rounds_trace same lout.walk rout.walk (lout.done.trans rout.done.symm)
  have last : e.last = f.last := by rw [lout.branch,rout.branch,same.start]
  have call : e.toReply = f.toReply := by rw [lout.call,rout.call,same.start,stack,stack,same.stack]
  have post := lout.restore.trans ((local_trace same).2.trans rout.restore.symm)
  obtain ⟨m,z,at1,entry1,run1,_⟩ := lout.reply
  obtain ⟨m',z',at2,entry2,run2,_⟩ := rout.reply
  have eq4 : Reply.X86_64.Comparable (response r) (response r) c c' (replyCall initial.rip m) (replyCall other.rip m') := by
    have left := (a.replyStep at1).2.2.2.2.1
    have right := (b.replyStep at2).2.2.2.2.1
    refine ⟨rfl,same.choices,same.bind,?_,?_⟩
    · rw [left.pc,right.pc,same.start]
    · rw [left.sp,right.sp]
  have tr4 := links.send.publicTrace auth auth' l i k (response r) (response r) (loan l code) c c' _ _
    entry1 entry2 eq4 _ _ _ _ run1 run2
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨front,middle,last,call,tr4,post⟩

theorem termination (h : Interface auth r c initial) :
    (∃ e v, Execution c initial e v) ∧
    (∀ e v, Execution c initial e v → Budget r c initial e.steps) := by
  obtain ⟨f,w,run,bound⟩ := run_bounded h
  refine ⟨⟨f,w,run⟩,?_⟩
  intro e v other
  rw [public_trace h h ⟨⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ other run]
  exact bound

end Discv5.NodesSend.X86_64
