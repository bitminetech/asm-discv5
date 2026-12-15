import Proofs.Discv5ShellReceiveMacOSArm64PollBranch
import Proofs.Discv5ShellReceiveMacOSArm64CopyoutFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (WaitPlan)

def pollWord (value : Address) := (value.truncate 32).zeroExtend 64

/-- libSystem can leave the upper return bits unspecified, and can alter
both errno and revents. Only the specified low word drives the branches. -/
structure PollReply {mode : WaitPlan} (poll : SocketPoll mode)
    (process : ProcessView) (s : State) (reply : ServiceReturn) : Prop where
  writes : ∃ flags errno, reply.memory =
    (s.mem.write16 (s.sp + 206) flags).write32 process.errnoAddress errno
  result : match poll with
    | .error errno _ => pollWord reply.value = 0xffffffff ∧
        reply.memory.read32 process.errnoAddress = errno.toBitVec
    | .ready flags _ => pollWord reply.value = 1 ∧
        reply.memory.read16 (s.sp + 206) = flags.toBitVec
    | .timeout _ => pollWord reply.value = 0 ∧ reply.memory.read16 (s.sp + 206) = 0
    | .pending | .canceled => False

def pollDest {mode : WaitPlan} : SocketPoll mode → Nat
  | .error .. => 209
  | .ready .. => 180
  | .timeout .. => 178
  | .pending | .canceled => 0

theorem response_frame {base stop event : Address} {s : State} {exports : String → Address}
    {process : ProcessView} {mode : WaitPlan} {poll : SocketPoll mode} {reply : ServiceReturn}
    (h : ErrorLoans base stop exports process s.sp event s.mem)
    (result : PollReply poll process s reply)
    (bits : WritableSpan base (s.sp + 206) 2)
    (err : WritableSpan base process.errnoAddress 4) :
    ErrorLoans base stop exports process s.sp event reply.memory ∧
      ∀ a, Apart a (s.sp + 206) 2 → Apart a process.errnoAddress 4 →
        reply.memory.cells a = s.mem.cells a := by
  obtain ⟨flags, errno, memory⟩ := result.writes
  rw [memory]
  constructor
  · apply ErrorLoans.word _ err
    unfold Memory.write16
    exact (h.byte (bits 0 (by decide)) _).byte (bits 1 (by decide)) _
  · intro a apart outside
    rw [word_outside _ _ outside]
    simp only [Memory.write16, Memory.write8, if_neg (Ne.symm (apart 0 (by decide))),
      if_neg (Ne.symm (apart 1 (by decide)))]

theorem response_test {base stop : Address} {s : State}
    {process : ProcessView} {mode : WaitPlan} {poll : SocketPoll mode} {reply : ServiceReturn}
    (result : PollReply poll process s reply) (abi : ABICompletion)
    (loaded : Loaded Linked.words base reply.memory) (running : s.status = .Running)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop) (link : s.readReg64 .lr = sitePC base 176) :
    let u := resume s abi reply
    let t := u.setPC (sitePC base (pollDest poll))
    ∃ trace, trace.length ≤ 2 ∧ Segment base stop u trace t ∧
      t.status = .Running ∧ t.mem = reply.memory ∧ t.sp = s.sp ∧ Kept s t := by
  let u := resume s abi reply
  obtain ⟨pc,sp,_,_,active,kept⟩ := poll_resume running link abi reply
  have low : u.readReg .W32 .x0 = pollWord reply.value := by
    change ((u.readReg64 .x0).truncate 32).zeroExtend 64 = _
    rfl
  have branch : (if (u.readReg .W32 .x0).getLsbD 31 then 209
      else if u.readReg .W32 .x0 = 0 then 178 else 180) = pollDest poll := by
    rw [low]
    have spec := result.result
    cases poll <;> simp only at spec
    all_goals first | contradiction | rw [spec.1]; simp only [pollDest]; decide +kernel
  obtain ⟨trace,n,_,run⟩ := poll_test (s := u) loaded active outside pc
  rw [branch] at run
  exact ⟨trace,n,run,active,rfl,sp,⟨kept.socket,kept.deadline,kept.event⟩⟩

end Discv5.ShellReceive.MacOS.ARM64
