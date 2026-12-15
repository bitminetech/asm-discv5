import Proofs.Discv5ShellReceiveMacOSX86PollBranch
import Proofs.Discv5ShellReceiveMacOSCalls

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

def NativePollApart (process : ProcessView) (sp a : Val) :=
  ApartBytes (sp + 158) a 2 ∧ ApartBytes process.errnoAddress a 4

/-- POSIX specifies the low 32 bits of the result. The high bits and any
    changes to revents on failure are unconstrained. -/
def PollResponse {mode : WaitPlan} (poll : SocketPoll mode) (process : ProcessView)
    (sp : Val) (api : Cpu) (reply : Return) : Prop :=
  (∀ a, NativePollApart process sp a → reply.memory.read a = api.mem.read a) ∧
  match poll with
  | .ready flags _ => Value.trunc .d reply.value = 1 ∧
      reply.memory.readSize .w (sp + 158) = flags.toBitVec.zeroExtend 64
  | .timeout _ => Value.trunc .d reply.value = 0 ∧
      reply.memory.readSize .w (sp + 158) = 0
  | .error errno _ => Value.trunc .d reply.value = 0xffffffff ∧
      reply.memory.readSize .d process.errnoAddress = errno.toBitVec.zeroExtend 64
  | .pending | .canceled => False

def pollTarget {mode : WaitPlan} (base : Val) : SocketPoll mode → Val
  | .ready .. => base + 741
  | .timeout .. => base + 874
  | .error .. => base + 866
  | .pending | .canceled => 0

theorem poll_sign (x : Val) :
    x.getLsbD 31 = (Value.trunc .d x).getLsbD 31 := by
  change _ = (x &&& 0xffffffff#64).getLsbD 31
  rw [BitVec.getLsbD_and, show (0xffffffff#64).getLsbD 31 = true by decide, Bool.and_true]

theorem poll_response_target {mode : WaitPlan} {poll : SocketPoll mode} {process : ProcessView}
    {sp : Val} {api u : Cpu} {reply : Return} (response : PollResponse poll process sp api reply)
    (value : u.regs.rax = reply.value) (base : Val) :
    (if errorBit u then base + 866 else if zeroResponse u then base + 874 else base + 741) =
      pollTarget base poll := by
  have facts := response.2
  unfold errorBit zeroResponse Value.isZero
  rw [value, poll_sign]
  cases poll with
  | pending | canceled => exact False.elim facts
  | ready flags nonzero =>
    rw [show Value.trunc .d reply.value = 1 from facts.1]
    rfl
  | timeout now =>
    rw [show Value.trunc .d reply.value = 0 from facts.1]
    rfl
  | error errno valid =>
    rw [show Value.trunc .d reply.value = 0xffffffff from facts.1]
    rfl

def afterPoll (exports : String → Val) (v : Cpu) (volatile : NativeVolatile) (reply : Return) :=
  resume (pollAt exports v) volatile reply

structure PostPoll (s : Cpu) (exports : String → Val) (t : Cpu) : Prop where
  live : t.ms = none
  forward : t.flags.df = false
  stable : Stable s exports t.mem
  stack : t.regs.rsp = s.regs.rsp - 264
  socket : t.regs.rbx = s.regs.rdi
  event : t.regs.r12 = s.regs.rdx
  cleared : t.regs.r13 = 0

theorem poll_response_segment {s v : Cpu} {exports : String → Val}
    {mode : WaitPlan} {poll : SocketPoll mode} {process : ProcessView}
    {reply : Return} (volatile : NativeVolatile)
    (context : Context s exports v) (outside : ReturnOutside s)
    (loans : ServiceLoans s (singlePollCall v) exports pollImport)
    (response : PollResponse poll process v.regs.rsp (pollAt exports v) reply)
    (grant : Excludes s (NativePollApart process v.regs.rsp))
    (error : canonical (s.rip + 866) = true) (idle : canonical (s.rip + 874) = true) :
    let u := afterPoll exports v volatile reply
    let t := pollBranch u
    ∃ trace, Segment s.rip (continuation s) u trace t ∧ trace.length ≤ 4 ∧
      PostPoll s exports t ∧ t.rip = pollTarget s.rip poll ∧ t.mem = reply.memory := by
  obtain ⟨_, retained, _⟩ := service_call poll_member (by decide +kernel) loans
  obtain ⟨next, stack, live, value, mem, socket, _, event, _, _, _, df⟩ :=
    service_return poll_member (by decide +kernel) loans volatile reply
  let u := afterPoll exports v volatile reply
  have stable : Stable s exports u.mem := retained.preserved grant response.1
  have pc : u.rip = s.rip + 724 := by
    rw [show u.rip = _ from next, importLink, poll_location.1, BitVec.add_assoc]; rfl
  obtain ⟨trace, k, _, run, target, active, same, regs, flags⟩ :=
    poll_branch_segment (s := s) (u := u) live pc stable.image outside error idle
  refine ⟨trace, run, k, ⟨active, flags.trans (df.trans context.forward), ?_, ?_, ?_, ?_, ?_⟩,
    target.trans (poll_response_target response value _), same.trans mem⟩
  · rw [same]; exact stable
  · rw [regs]; exact stack.trans context.stack
  · rw [regs]; exact socket.trans context.socket
  · rw [regs]; exact event.trans context.event
  · rw [regs]

end Discv5.ShellReceive.MacOS.X86_64
