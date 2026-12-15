import Proofs.Discv5ShellReceiveMacOSArm64PollContinuation

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSWait (WaitPlan)

structure PollCalls where
  native : State → ServiceReturn
  poll : ABICompletion
  receive : ABICompletion
  lookup : ABICompletion

def SingleRun (base stop : Address) (exports : String → Address) (s : State)
    (process : ProcessView) (choices : PollCalls) {mode : WaitPlan} (poll : SocketPoll mode)
    {req : ReceiveRequest} (reply : NativeReceive req) (trace : List Observation) (out : State) :=
  ∃ api front r branch tail, trace = front ++ branch ++ tail ∧ r = choices.native api ∧
    PollPrefix base stop exports s mode front api ∧ PollReply poll process api r ∧
    Segment base stop (resume api choices.poll r) branch (afterPoll base api poll choices.poll r) ∧
    PollExit base stop exports (afterPoll base api poll choices.poll r) process
      choices.receive choices.lookup reply tail out

theorem single_wait {base stop : Address} {s : State} {exports : String → Address}
    {mode : WaitPlan} {process : ProcessView} {req : ReceiveRequest}
    (choices : PollCalls) (poll : SocketPoll mode) (reply : NativeReceive req)
    (h : PollSpace base stop exports s process) (live : s.status = .Running)
    (target : WaitTarget base s mode) (single : mode = .immediate ∨ mode = .infinite)
    (response : ∀ api, PollBoundary base stop exports s api process →
      ∃ r, r = choices.native api ∧ PollReply poll process api r ∧ (pollDest poll = 180 →
        ReadyLoans base stop exports (afterPoll base api poll choices.poll r)
          process choices.receive reply)) :
    ∃ trace out event, SingleRun base stop exports s process choices poll reply trace out ∧
      trace.length ≤ 104 ∧ Reloaded s out ∧
      EventImage out.mem (s.readReg64 (.gpr 21)) event ∧
      poll.finish req reply.reply = .returned event := by
  obtain ⟨api,front,linkToPoll,n,link,active,sp,args,frame,memory⟩ :=
    poll_prefix h.input h.record h.slide live target single
  have call : PollBoundary base stop exports s api process := ⟨link,active,sp,args,frame,memory⟩
  obtain ⟨r,specific,result,ready⟩ := response api call
  obtain ⟨tr,m,branch,running,saved,kept,grants,safe,aligned⟩ :=
    poll_continuation choices.poll h call result
  let t := afterPoll base api poll choices.poll r
  obtain ⟨out,tail,event,run,k,restored,image,done⟩ :=
    poll_exit (s := t) reply choices.receive choices.lookup result rfl rfl running grants safe
      aligned h.slide ready
  have eventReg : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := kept.event
  rw [eventReg] at image
  refine ⟨_,out,event,⟨api,front,r,tr,tail,rfl,specific,linkToPoll,result,branch,run⟩,?_,
    saved.reload restored,image,done⟩
  rw [List.length_append,List.length_append]
  omega

theorem poll_suspension {base stop : Address} {s : State} {exports : String → Address}
    {mode : WaitPlan} {process : ProcessView} {req : ReceiveRequest}
    (poll : SocketPoll mode) (reply : NativeReceive req)
    (h : PollSpace base stop exports s process) (live : s.status = .Running)
    (target : WaitTarget base s mode) (single : mode = .immediate ∨ mode = .infinite)
    (suspended : poll = .pending ∨ poll = .canceled) :
    ∃ api trace, trace.length ≤ 12 ∧ PollPrefix base stop exports s mode trace api ∧
      PollBoundary base stop exports s api process ∧
      (∀ r, ¬PollReply poll process api r) ∧
      ((poll = .pending ∧ poll.finish req reply.reply = .pending) ∨
       (poll = .canceled ∧ poll.finish req reply.reply = .canceled)) := by
  obtain ⟨api,front,run,n,link,active,sp,args,frame,memory⟩ :=
    poll_prefix h.input h.record h.slide live target single
  refine ⟨api,front,n,run,⟨link,active,sp,args,frame,memory⟩,?_,?_⟩
  · intro r result
    rcases suspended with rfl | rfl <;> exact result.result
  · rcases suspended with rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩

end Discv5.ShellReceive.MacOS.ARM64
