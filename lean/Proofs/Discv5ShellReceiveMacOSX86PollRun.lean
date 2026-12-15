import Proofs.Discv5ShellReceiveMacOSX86SingleWait

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

open Discv5.ShellReceive (ReceiveRequest Event packetCapacity senderCapacity)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
open Discv5.ShellEndpoint.X86_64 (Entry)
open Discv5.Zero.X86_64 (Grants)

namespace Clock
open Discv5.ShellNow.X86_64.MacOS
abbrev Rights := Discv5.ShellNow.X86_64.MacOS.Grants
abbrev Enabled := Discv5.ShellNow.X86_64.MacOS.Entry
abbrev Trace := List Discv5.ShellNow.X86_64.MacOS.Observation
abbrev Run := Discv5.ShellNow.X86_64.MacOS.Replay
end Clock

structure PollTrace where
  entry : List Access
  clock : Clock.Trace
  dispatch : List Access
  setup : List Access
  finish : List Access

def PollTrace.length (t : PollTrace) :=
  t.entry.length + t.clock.length + t.dispatch.length + t.setup.length + t.finish.length

def SingleRun (s : Cpu) (api : Val) (exports : String → Val) (process : ProcessView)
    (c : ClockReply) (choices : PollReplies) {req : ReceiveRequest} (reply : NativeReceive req)
    (poll : SocketPoll (waitPlan s c)) (tr : PollTrace) (out : Cpu) : Prop :=
  ∃ u v w returned, Segment s.rip (continuation s) s tr.entry (clockChild s) ∧
    Clock.Run api (LocalCall.link s.rip .now) c (clockChild s) tr.clock u ∧
    Segment s.rip (continuation s) u tr.dispatch v ∧
    PollPrefix s v w exports (waitPlan s c) tr.setup ∧
    PollResponse poll process w.regs.rsp (pollAt exports w) returned ∧
    PollSuffix s w exports process choices reply returned tr.finish out

structure SingleEntry (s : Cpu) (exports : String → Val) (process : ProcessView)
    (api : Val) (rights : Clock.Rights) (req : ReceiveRequest) : Prop where
  entry : EntryLoans s exports
  setup : PollSpace s process
  layout : RequestLayout s req
  imported : Clock.Enabled rights api (clockChild s)
  infinite : canonical (s.rip + 677) = true
  immediate : canonical (s.rip + 684) = true

theorem single_run {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {rights : Clock.Rights} {c : ClockReply} {req : ReceiveRequest} {event : Event}
    (e : SingleEntry s exports process api rights req) (choices : PollReplies)
    (reply : NativeReceive req) (poll : SocketPoll (waitPlan s c)) (select : NoTimer (waitPlan s c))
    (finish : poll.finish req reply.reply = .returned event) (g : Grants)
    (responses : ∀ v, PollEntry s v exports (waitPlan s c) →
      ∃ returned, PollResponse poll process v.regs.rsp (pollAt exports v) returned ∧
        ∀ flags nonzero, poll = .ready flags nonzero →
          SenderGrants (pollBranch (afterPoll exports v choices.poll returned))
            exports process choices.receive reply g) :
    ∃ tr out, SingleRun s api exports process c choices reply poll tr out ∧
      tr.length ≤ 112 ∧ Restored s out ∧ EventImage s out event ∧
      Completion req (waitPlan s c) c.value.toNat event ∧
      (event = .idle 0 → Expiry intelScale (deadlineValue s).toNat c.value.toNat c.value.toNat) := by
  obtain ⟨front, clock, branch, u, v, start, now, _, dispatch, n, decision⟩ :=
    entry_decision e.entry api rights c e.imported e.infinite e.immediate
  obtain ⟨setup, w, k, run⟩ := single_prefix decision e.setup.call select
  have call : PollEntry s w exports (waitPlan s c) := by
    obtain ⟨_, _, call, _⟩ := run
    exact call
  obtain ⟨returned, native, sender⟩ := responses w call
  obtain ⟨last, out, done, m, restored, image⟩ := single_suffix choices reply e.setup e.layout
    call returned native finish g sender
  have result : Completion req (waitPlan s c) c.value.toNat event :=
    SocketPoll.refines req reply.reply reply.accepted poll finish
  refine ⟨⟨front, clock, branch, setup, last⟩, out,
    ⟨u, v, w, returned, start, now, dispatch, run, native, done⟩, ?_,
    restored, image, result, ?_⟩
  · dsimp only [PollTrace.length]; omega
  · intro zero
    subst event
    exact zero_idle_has_clock_evidence (Nat.le_refl _) result

end Discv5.ShellReceive.MacOS.X86_64
