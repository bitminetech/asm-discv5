import Proofs.Discv5ShellReceiveMacOSX86PollTail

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

structure PollSpace (s : Cpu) (process : ProcessView) : Prop where
  call : PollLoans s
  receive : ReceiveSpace s process
  socket : ∀ i < 8, PollUnchanged (s.regs.rsp - 264) process (s.regs.rdi + BitVec.ofNat 64 i)
  native : Excludes s (NativePollApart process (s.regs.rsp - 264))

structure PollEntry (s v : Cpu) (exports : String → Val) (mode : WaitPlan) : Prop where
  state : Context s exports v
  loans : ServiceLoans s (singlePollCall v) exports pollImport
  call : ServiceRun s (singlePollCall v) exports pollImport (pollAt exports v)
  poll : (pollAt exports v).rip = exports "_poll"
  requestAt : request .poll (pollAt exports v) = .poll (v.regs.rsp + 152) 1
    (UInt32.ofBitVec ((pollTimeout mode).truncate 32))
  record : SingleRecord s v.regs.rsp (pollAt exports v).mem

def PollPrefix (s u v : Cpu) (exports : String → Val) (mode : WaitPlan)
    (trace : List Access) : Prop :=
  ∃ setup, Segment s.rip (continuation s) u setup (singlePollCall v) ∧
    PollEntry s v exports mode ∧ trace = setup ++
      [observe (singlePollCall v) (importedCall pollImport)] ++
      stubTrace (beforeService pollImport (singlePollCall v)) pollImport

theorem single_prefix {s u : Cpu} {exports : String → Val} {c : ClockReply}
    (entry : Decision s exports c u) (loans : PollLoans s) (select : NoTimer (waitPlan s c)) :
    ∃ trace v, trace.length ≤ 9 ∧ PollPrefix s u v exports (waitPlan s c) trace := by
  obtain ⟨setup, v, run, k, context, service, call, symbol, args, record, _⟩ :=
    poll_invocation entry loans select
  refine ⟨_, v, ?_, setup, run, ⟨context, service, call, symbol, args, record⟩, rfl⟩
  simp only [List.length_append, List.length_singleton, stubTrace]
  omega

structure PollReplies where
  native : Val → Cpu → Return
  poll : NativeVolatile
  receive : NativeVolatile
  lookup : NativeVolatile

def PollSuffix (s v : Cpu) (exports : String → Val) (process : ProcessView)
    (choices : PollReplies) {req : ReceiveRequest} (reply : NativeReceive req)
    (returned : Return) (trace : List Access) (out : Cpu) : Prop :=
  let start := afterPoll exports v choices.poll returned
  ∃ branch tail, Segment s.rip (continuation s) start branch (pollBranch start) ∧
    PollTail s (pollBranch start) exports process choices.receive choices.lookup reply tail out ∧
    trace = branch ++ tail ∧ out.rip = continuation s

theorem single_suffix {s v : Cpu} {exports : String → Val} {process : ProcessView}
    {mode : WaitPlan} {poll : SocketPoll mode} {req : ReceiveRequest} {event : Event}
    (choices : PollReplies) (reply : NativeReceive req) (space : PollSpace s process)
    (layout : RequestLayout s req) (entry : PollEntry s v exports mode) (returned : Return)
    (native : PollResponse poll process v.regs.rsp (pollAt exports v) returned)
    (finish : poll.finish req reply.reply = .returned event)
    (g : Grants) (sender : ∀ flags nonzero, poll = .ready flags nonzero →
      SenderGrants (pollBranch (afterPoll exports v choices.poll returned)) exports process
        choices.receive reply g) :
    ∃ trace out, PollSuffix s v exports process choices reply returned trace out ∧
      trace.length ≤ 77 ∧ Restored s out ∧ EventImage s out event := by
  obtain ⟨front, run, k, post, target, memory⟩ :=
    poll_response_segment choices.poll entry.state space.call.outside entry.loans native
      (by rw [entry.state.stack]; exact space.native) space.receive.landing space.receive.idle
  have state := post_context entry.state post entry.loans native memory space.socket
  obtain ⟨tail, out, done, n, restored, bytes⟩ :=
    poll_tail choices.receive choices.lookup reply space.receive layout state post.cleared target
      memory native finish g sender
  refine ⟨_, out, ⟨front, tail, run, done, rfl, restored.pc⟩, ?_, restored, bytes⟩
  rw [List.length_append]; omega

end Discv5.ShellReceive.MacOS.X86_64
