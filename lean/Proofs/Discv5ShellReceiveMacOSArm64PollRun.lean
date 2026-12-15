import Proofs.Discv5ShellReceiveMacOSArm64WaitStart
import Proofs.Discv5ShellReceiveMacOSArm64ReceiveCancel

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Now (childState savedBase afterSaves ReturnedFrame)

structure PollTrace where
  start : StartTrace
  tail : List Observation

def PollTrace.length (tr : PollTrace) := tr.start.length + tr.tail.length

def PollRun (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (samples : ClockSamples) (choices : PollCalls)
    (poll : SocketPoll (samples.wait s)) {req : ReceiveRequest} (reply : NativeReceive req)
    (trace : PollTrace) (out : State) : Prop :=
  ∃ u, StartRun s api exports samples trace.start u ∧
    SingleRun s.pc (s.readReg64 .lr) exports u process choices poll reply trace.tail out

structure AtWait (s u : State) (samples : ClockSamples) : Prop where
  saved : SavedFrame (childState s) u
  context : u.readReg64 (.gpr 19) = s.readReg64 .x0
  due : u.readReg64 (.gpr 20) = s.readReg64 .x1
  event : u.readReg64 (.gpr 21) = s.readReg64 .x2
  memory : u.mem = (afterSaves s |>.write32 (savedBase s + 216) samples.params.numerator
    |>.write32 (savedBase s + 216 + 4) samples.params.denominator)

theorem poll_run {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest}
    (e : WaitLoans s api exports process) (samples : ClockSamples) (choices : PollCalls)
    (poll : SocketPoll (samples.wait s)) (reply : NativeReceive req)
    (single : samples.wait s = .immediate ∨ samples.wait s = .infinite)
    (response : ∀ u call, AtWait s u samples →
      PollSpace s.pc (s.readReg64 .lr) exports u process →
      PollBoundary s.pc (s.readReg64 .lr) exports u call process →
      ∃ r, r = choices.native call ∧ PollReply poll process call r ∧ (pollDest poll = 180 →
        ReadyLoans s.pc (s.readReg64 .lr) exports (afterPoll s.pc call poll choices.poll r)
          process choices.receive reply)) :
    ∃ trace out event, PollRun s api exports process samples choices poll reply trace out ∧
      trace.length ≤ 170 ∧ ReturnedFrame s out ∧ EventImage out.mem (s.readReg64 .x2) event ∧
      poll.finish req reply.reply = .returned event ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) := by
  obtain ⟨front,u,run,k,target,live,space,saved,ctx,due,dest,writes⟩ := start_run e samples
  have header : AtWait s u samples := ⟨saved,ctx,due,dest,writes⟩
  obtain ⟨tail,out,event,steps,m,restored,image,finish⟩ :=
    single_wait choices poll reply space live target single (fun v => response u v header space)
  rw [dest] at image
  have result : Completion req (samples.wait s) samples.origin event :=
    SocketPoll.refines req reply.reply reply.accepted poll finish
  refine ⟨⟨front,tail⟩,out,event,⟨u,run,steps⟩,?_,Now.restored_entry saved restored,image,finish,result,?_⟩
  · dsimp only [PollTrace.length]; omega
  · intro zero
    subst event
    exact zero_idle_has_clock_evidence samples.ordered result

end Discv5.ShellReceive.MacOS.ARM64
