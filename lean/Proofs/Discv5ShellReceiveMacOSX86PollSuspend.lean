import Proofs.Discv5ShellReceiveMacOSX86ReceiveCancel

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive (ReceiveRequest)

def AtPoll (s : Cpu) (api : Val) (exports : String → Val) (c : ClockReply)
    (tr : PollTrace) (v : Cpu) : Prop :=
  ∃ u w, Segment s.rip (continuation s) s tr.entry (clockChild s) ∧
    Clock.Returned api (LocalCall.link s.rip .now) c (clockChild s) tr.clock u ∧
    Segment s.rip (continuation s) u tr.dispatch w ∧
    PollPrefix s w v exports (waitPlan s c) tr.setup

theorem poll_suspension {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {rights : Clock.Rights} {c : ClockReply} {req : ReceiveRequest}
    (e : SingleEntry s exports process api rights req)
    (reply : NativeReceive req) (poll : SocketPoll (waitPlan s c)) (select : NoTimer (waitPlan s c))
    (suspended : poll = .pending ∨ poll = .canceled) :
    ∃ tr v, AtPoll s api exports c tr v ∧ tr.length ≤ 35 ∧ tr.finish = [] ∧
      (∀ r, ¬PollResponse poll process v.regs.rsp (pollAt exports v) r) ∧
      ((poll = .pending ∧ poll.finish req reply.reply = .pending) ∨
       (poll = .canceled ∧ poll.finish req reply.reply = .canceled)) := by
  obtain ⟨front, clock, branch, u, v, start, now, _, dispatch, n, decision⟩ :=
    entry_decision e.entry api rights c (Clock.clock_entry e.entry e.clock) e.infinite e.immediate
  obtain ⟨setup, w, k, run⟩ := single_prefix decision e.setup.call select
  refine ⟨⟨front,clock,branch,setup,[]⟩,w,⟨u,v,start,now,dispatch,run⟩,?_,rfl,?_,?_⟩
  · dsimp only [PollTrace.length, List.length_nil]; omega
  · intro r result
    rcases suspended with rfl | rfl <;> exact result.2
  · rcases suspended with rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩

theorem receive_suspension {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {rights : Clock.Rights} {c : ClockReply} {req : ReceiveRequest}
    (e : SingleEntry s exports process api rights req)
    (select : NoTimer (waitPlan s c)) (flags : UInt16) (ready : flags ≠ 0)
    (volatile : NativeVolatile)
    (response : ∀ v, PollEntry s v exports (waitPlan s c) →
      ∃ returned, PollResponse (.ready (plan := waitPlan s c) flags ready) process v.regs.rsp
        (pollAt exports v) returned) :
    ∃ tr v returned first tail native,
      AtPoll s api exports c tr v ∧ tr.length ≤ 48 ∧ tr.finish = first ++ tail ∧
      PollResponse (.ready (plan := waitPlan s c) flags ready) process v.regs.rsp
        (pollAt exports v) returned ∧
      Segment s.rip (continuation s) (afterPoll exports v volatile returned) first
        (pollBranch (afterPoll exports v volatile returned)) ∧
      ReceivePrefix s (pollBranch (afterPoll exports v volatile returned)) exports req tail native ∧
      native.ms = none := by
  obtain ⟨front, clock, branch, u, v, start, now, _, dispatch, n, decision⟩ :=
    entry_decision e.entry api rights c (Clock.clock_entry e.entry e.clock) e.infinite e.immediate
  obtain ⟨setup, w, k, run⟩ := single_prefix decision e.setup.call select
  have call : PollEntry s w exports (waitPlan s c) := by
    obtain ⟨_, _, call, _⟩ := run
    exact call
  obtain ⟨returned,native⟩ := response w call
  obtain ⟨first,tail,target,steps,atService,m,live⟩ :=
    cancel_after_poll e.setup e.layout call volatile flags ready returned native
  refine ⟨⟨front,clock,branch,setup,first ++ tail⟩,w,returned,first,tail,target,
    ⟨u,v,start,now,dispatch,run⟩,?_,rfl,native,steps,atService,live⟩
  simp only [PollTrace.length,List.length_append]
  omega

end Discv5.ShellReceive.MacOS.X86_64
