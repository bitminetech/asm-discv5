import Proofs.Discv5ShellReceiveMacOSX86SenderGrant

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry code inputRegion outputRegion returnSlot)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Baseline (Region)
open Discv5.ShellReceive (ReceiveRequest Datagram senderCapacity)

open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.Bucket.X86_64 (writeN_outside)

structure PollOutput where
  value : Val
  flags : UInt16
  errno : UInt32

def PollOutput.Matches {mode : WaitPlan} (result : PollOutput) : SocketPoll mode → Prop
  | .error errno _ => Value.trunc .d result.value = 0xffffffff ∧ result.errno = errno
  | .ready flags _ => Value.trunc .d result.value = 1 ∧ result.flags = flags
  | .timeout _ => Value.trunc .d result.value = 0 ∧ result.flags = 0
  | .pending | .canceled => False

def PollOutput.apply (r : PollOutput) (p : ProcessView) (sp : Val) (call : Cpu) : Return :=
  ⟨r.value,setErrno p (call.mem.writeSize .w (sp + 158) (r.flags.toBitVec.zeroExtend 64)) r.errno⟩

theorem copied_poll {mode : WaitPlan} {poll : SocketPoll mode} {r : PollOutput}
    (p : ProcessView) (sp : Val) (call : Cpu) (h : r.Matches poll)
    (apart : ∀ i < 2, ApartBytes p.errnoAddress (sp + 158 + BitVec.ofNat 64 i) 4) :
    PollResponse poll p sp call (r.apply p sp call) := by
  let m := call.mem.writeSize .w (sp + 158) (r.flags.toBitVec.zeroExtend 64)
  have flags : (setErrno p m r.errno).readSize .w (sp + 158) = r.flags.toBitVec.zeroExtend 64 := by
    refine Eq.trans ?_ (read_poll_word call.mem (sp + 158) r.flags.toBitVec)
    apply Mem.readN_congr
    exact fun i hi => writeN_outside m _ _ (r.errno.toBitVec.zeroExtend 64) 4 (apart i hi)
  constructor
  · intro a ok
    exact (writeN_outside m _ _ (r.errno.toBitVec.zeroExtend 64) 4 ok.2).trans
      (writeN_outside call.mem _ _ (r.flags.toBitVec.zeroExtend 64) 2 ok.1)
  cases poll with
  | error errno ok =>
    refine ⟨h.1,?_⟩
    change (setErrno p m r.errno).readSize .d p.errnoAddress = _
    rw [read_errno,h.2]
  | ready bits ok =>
    refine ⟨h.1,?_⟩
    rw [← h.2]; exact flags
  | timeout now =>
    have zero := h.2
    rw [zero] at flags
    exact ⟨h.1,flags⟩
  | canceled | pending => exact False.elim h

def PollOutput.calls (r : PollOutput) (p : ProcessView) (poll receive lookup : NativeVolatile) : PollReplies :=
  ⟨r.apply p,poll,receive,lookup⟩

open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive (Event)

theorem completed_poll {s : Cpu} {exports : String → Val} {process : ProcessView} {api : Val}
    {rights : Clock.Rights} {c : ClockReply} {req : ReceiveRequest} {event : Event} {g : Grants}
    (e : SingleEntry s exports process api rights req) (layout : Sender.Layout s g)
    (tls : ∀ i < 2, ApartBytes process.errnoAddress (s.regs.rsp - 264 + 158 + BitVec.ofNat 64 i) 4)
    (poll : SocketPoll (waitPlan s c)) (select : NoTimer (waitPlan s c))
    (r : PollOutput) (native : r.Matches poll) (reply : NativeReceive req)
    (copy : ∀ flags nonzero, poll = .ready flags nonzero → NativeCopy reply)
    (finish : poll.finish req reply.reply = .returned event)
    (wait receive lookup : NativeVolatile) :
    ∃ tr out, SingleRun s api exports process c (r.calls process wait receive lookup) reply poll tr out ∧
      tr.length ≤ 112 ∧
      (∀ obs ∈ tr.clock, Discv5.ShellNow.X86_64.MacOS.Granted rights api (clockChild s) obs) ∧
      Restored s out ∧ EventImage s out event ∧
      Completion req (waitPlan s c) c.value.toNat event ∧
      (event = .idle 0 → Expiry intelScale (deadlineValue s).toNat c.value.toNat c.value.toNat) := by
  apply single_run e _ reply poll select finish g
  intro v entry
  have ok := copied_poll process v.regs.rsp (pollAt exports v) native
    (by rw [entry.state.stack]; exact tls)
  refine ⟨_,rfl,ok,?_⟩
  intro flags nonzero ready
  exact poll_grants e.setup e.layout layout (r.calls process wait receive lookup) reply entry _ ok
    ready (copy flags nonzero ready)

end Discv5.ShellReceive.MacOS.X86_64
