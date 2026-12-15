import Proofs.Discv5ShellReceiveMacOSX86Completed

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.Bucket.X86_64 (continuation)

def Waiting (i : Input) (c : ClockReply) (tr : Trace) (w : Cpu) : Prop :=
  ∃ u v, Segment i.s.rip (continuation i.s) i.s tr.entry (clockChild i.s) ∧
    Clock.Returned i.api (LocalCall.link i.s.rip .now) c (clockChild i.s) tr.clock u ∧
    Segment i.s.rip (continuation i.s) u tr.dispatch v ∧
    PollPrefix i.s v w i.exports (waitPlan i.s c) tr.timed

theorem single_wait (g : Loans i) (mode : NoTimer (waitPlan i.s c)) :
    ∃ tr w, Waiting i c tr w ∧ tr.length ≤ 35 ∧ ClockGranted i.s i.api i.rights tr.clock ∧
      PollEntry i.s w i.exports (waitPlan i.s c) ∧ (pollAt i.exports w).ms = none := by
  have e := g.entry.start
  obtain ⟨front,clock,branch,u,v,start,now,granted,dispatch,n,decision⟩ :=
    entry_decision e.entry i.api i.rights c (Clock.clock_entry e.entry e.clock)
      e.infinite e.immediate
  obtain ⟨setup,w,k,run⟩ := single_prefix decision e.setup.call mode
  have call : PollEntry i.s w i.exports (waitPlan i.s c) := by
    obtain ⟨_,_,call,_⟩ := run
    exact call
  obtain ⟨_,_,_,_,_,_,live⟩ := service_call poll_member (by decide +kernel) call.loans
  exact ⟨⟨front,clock,branch,setup⟩,w,⟨u,v,start,now,dispatch,run⟩,
    by dsimp only [Trace.length]; omega,granted,call,live⟩

def SingleReceiving (i : Input) (c : ClockReply) (out : PollOutput) (wait : NativeVolatile)
    (tr : Trace) (v : Cpu) : Prop :=
  ∃ front mid tail w, tr.timed = front ++ mid ++ tail ∧ Waiting i c {tr with timed := front} w ∧
    let returned := out.apply i.process w.regs.rsp (pollAt i.exports w)
    let start := afterPoll i.exports w wait returned
    Segment i.s.rip (continuation i.s) start mid (pollBranch start) ∧
      ReceivePrefix i.s (pollBranch start) i.exports i.req tail v

theorem single_receiving (g : Loans i) (mode : NoTimer (waitPlan i.s c))
    (flags : UInt16) (ready : flags ≠ 0) (out : PollOutput)
    (ok : out.Matches (.ready (plan := waitPlan i.s c) flags ready)) (wait : NativeVolatile) :
    ∃ tr v, SingleReceiving i c out wait tr v ∧ tr.length ≤ 48 ∧
      ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none := by
  obtain ⟨start,w,run,n,granted,entry,_⟩ := single_wait g mode
  have space := g.entry.start.setup
  have layout := g.entry.start.layout
  have native := copied_poll i.process w.regs.rsp (pollAt i.exports w) ok
    (by rw [entry.state.stack]; exact g.tls)
  obtain ⟨mid,step,k,post,pc,memory⟩ :=
    poll_response_segment wait entry.state space.call.outside entry.loans native
      (by rw [entry.state.stack]; exact space.native) space.receive.landing space.receive.idle
  have state := post_context entry.state post entry.loans native memory space.socket
  let t := pollBranch (afterPoll i.exports w wait (out.apply i.process w.regs.rsp (pollAt i.exports w)))
  have fd : receiveFD t = i.req.socket.descriptor.toUInt32 := by
    rw [receiveFD,state.descriptor]; exact layout.socket
  have e : DatagramEntry i.s t i.process i.exports i.req :=
    ⟨(state.receive_loans space.receive).1,pc,state.live,state.event,fd,layout.size,layout.addressSize⟩
  obtain ⟨tail,v,body,l,live⟩ := receive_prefix e
  refine ⟨{start with timed := start.timed ++ mid ++ tail},v,
    ⟨start.timed,mid,tail,w,rfl,run,step,body⟩,?_,granted,live⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
