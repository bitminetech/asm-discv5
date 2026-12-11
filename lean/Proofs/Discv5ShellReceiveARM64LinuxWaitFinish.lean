import Proofs.Discv5ShellReceiveARM64LinuxWaitRun

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

def WaitResult.slot : WaitResult → Slot
  | .idle _ => 76
  | .ready => 44

def WaitResult.Regs (t : State) : WaitResult → Prop
  | .idle errno => t.readReg64 (.gpr 9) = errno.toBitVec
  | .ready => True

theorem terminal_poll {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 31) (completion : PollCompletion) (interval : Interval)
    (raw : t.readReg64 .x0 = completion.result)
    (receipt : PollReceipt ⟨socket, interval⟩ completion)
    (last : completion.reply = .timedOut → t.readReg64 (.gpr 22) = 0) :
    ∃ trace u, Replay s t trace [] u ∧ trace.length ≤ 6 ∧
      Cursor s u (pollResult completion.reply).slot ∧ (pollResult completion.reply).Regs u := by
  obtain ⟨trace, steps, bound, route⟩ := dispatch_poll e start completion interval raw receipt.reply
  cases reply : completion.reply with
  | timedOut =>
    have zero := last reply
    simp only [reply, pollRoute, if_pos zero] at steps route
    exact ⟨trace, _, steps, by omega, route, rfl⟩
  | signaled bits =>
    simp only [reply, pollRoute] at steps route
    exact ⟨trace, _, steps, by omega, route, trivial⟩
  | failed errno =>
    simp only [reply, pollRoute] at steps route
    have n := normalize_errno e route.frame route.running route.position
    refine ⟨_, _, steps.append n, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · refine ⟨route.frame, route.saved, route.running, route.stack, route.contextAddr, route.deadlineAddr,
        route.eventAddr, ?_⟩
      change pcAt s.pc 75 + 4#64 = pcAt s.pc 76
      exact pc_step (by decide)
    · have error : t.readReg64 .x0 = -(BitVec.ofNat 64 errno.toNat) := by
        simpa only [PollCompletion.result, reply] using raw
      change -t.readReg64 .x0 = (UInt64.ofNat errno.toNat).toBitVec
      rw [error, BitVec.neg_neg]
      rfl

private theorem remaining_word_nonzero {deadline : UInt64} {c : Completion}
    (positive : 0 < requestedMillis deadline c) :
    BitVec.ofNat 64 (requestedMillis deadline c) ≠ 0 := by
  have small : requestedMillis deadline c < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le ..) deadline.toBitVec.isLt
  intro zero
  have nums := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at nums
  exact (Nat.ne_of_gt positive) nums

private theorem positive_poll_timeout_tail {table socket deadline s setup} (e : Entry table socket deadline s)
    (first : Completion) (primary : PollCompletion)
    (receipt : PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary)
    (pending : Cursor s (readyPoll socket setup) pollSlot)
    (timer : (readyPoll socket setup).readReg64 .x2 = localBase s + (208 : Address))
    (nonzero : setup.readReg64 (.gpr 22) ≠ 0) (expired : primary.reply = .timedOut) :
    ∃ trace, Replay s (readyPoll socket setup) trace [.poll (pollCall (readyPoll socket setup)) primary]
      (pollConfirmArm s.pc (pollAfter socket setup primary)) ∧ trace.length ≤ 6 ∧
      Cursor s (pollConfirmArm s.pc (pollAfter socket setup primary)) 36 := by
  obtain ⟨finish, resumed⟩ := retire_poll_cursor e pending rfl
    (show (readyPoll socket (setup)).readReg64 .x0 = _ from
      congrArg (fun sp : Address => sp + 200) pending.stack)
    (.inr timer) primary
  obtain ⟨last, branching, branchLen, reached⟩ := dispatch_poll e resumed primary
    (.finite (requestedMillis deadline first)) rfl receipt.reply
  have notZero : (pollAfter socket (setup) primary).readReg64 (.gpr 22) ≠ 0 := by
    change (setup).readReg64 (.gpr 22) ≠ 0
    exact nonzero
  have route : (pollRoute s (pollAfter socket (setup) primary) primary.reply) =
      (36, pollConfirmArm s.pc (pollAfter socket (setup) primary)) := by
    rw [expired, pollRoute, if_neg notZero]
  change Replay s _ last []
    (pollRoute s (pollAfter socket (setup) primary) primary.reply).2 at branching
  change Cursor s (pollRoute s (pollAfter socket (setup) primary) primary.reply).2
    (pollRoute s (pollAfter socket (setup) primary) primary.reply).1 at reached
  rw [route] at branching reached
  refine ⟨_, finish.append branching, ?_, reached⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem positive_poll_timeout {table socket deadline s} (e : Entry table socket deadline s)
    (first : Completion) (primary : PollCompletion)
    (receipt : PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary)
    (positive : 0 < requestedMillis deadline first) (expired : primary.reply = .timedOut) :
    let trap := readyPoll socket (firstPollSetup first s deadline)
    let dispatched := pollConfirmArm s.pc (pollAfter socket (firstPollSetup first s deadline) primary)
    ∃ trace, Replay s s trace [.clock first, .poll (pollCall trap) primary] dispatched ∧
      trace.length ≤ 53 ∧ Cursor s dispatched 36 := by
  obtain ⟨pre, firstSteps, firstLen, pending, args, left⟩ := first_wait_pending e first
  have timer := congrArg PollCall.timeout args
  have nonzero : (firstPollSetup first s deadline).readReg64 (.gpr 22) ≠ 0 :=
    left ▸ remaining_word_nonzero positive
  obtain ⟨suffix, steps, len, reached⟩ :=
    positive_poll_timeout_tail e first primary receipt pending timer nonzero expired
  refine ⟨_, firstSteps.append steps, ?_, reached⟩
  simp only [List.length_append]
  omega

end Discv5.ShellReceive.ARM64.Linux
