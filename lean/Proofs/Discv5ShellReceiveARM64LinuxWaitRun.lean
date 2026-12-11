import Proofs.Discv5ShellReceiveARM64LinuxConfirmRun

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

def pollAfter (socket : Socket) (t : State) (completion : PollCompletion) : State :=
  let trap := readyPoll socket t
  returnFromTrap trap completion.result (completion.memory trap)

theorem poll_round {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 21) (pointer : t.readReg64 .x2 = 0 ∨ t.readReg64 .x2 = localBase s + 208)
    (completion : PollCompletion) (interval : Interval)
    (receipt : PollReceipt ⟨socket, interval⟩ completion) :
    let after := pollAfter socket t completion
    let route := pollRoute s after completion.reply
    ∃ trace, Replay s t trace [.poll (pollCall (readyPoll socket t)) completion] route.2 ∧
      trace.length ≤ 15 ∧ Cursor s route.2 route.1 ∧
      after.readReg64 .x0 = completion.result ∧ after.readReg64 (.gpr 22) = t.readReg64 (.gpr 22) := by
  dsimp only
  obtain ⟨front, prep, prepLen, trap⟩ := ready_poll_cursor e start
  have record : (readyPoll socket t).readReg64 .x0 = localBase s + (200 : Address) := by
    change t.sp + (200 : Address) = _
    rw [start.stack]
  obtain ⟨call, resumed⟩ := retire_poll_cursor e trap rfl record pointer completion
  obtain ⟨back, route, bound, routed⟩ := dispatch_poll e resumed completion interval rfl receipt.reply
  refine ⟨_, (prep.append call).append route, ?_, routed, rfl, rfl⟩
  simp only [List.length_append, prepLen, List.length_cons, List.length_nil]
  omega

theorem first_wait_pending {table socket deadline s} (e : Entry table socket deadline s)
    (c : Completion) :
    let setup := firstPollSetup c s deadline
    let trap := readyPoll socket setup
    ∃ trace, Replay s s trace [.clock c] trap ∧
      trace.length ≤ 47 ∧ Cursor s trap pollSlot ∧
      pollCall trap = ⟨73, localBase s + 200, 1, localBase s + 208, 0, 8,
        socket.descriptor.toBitVec.truncate 32, 1,
        some (timeoutSeconds (BitVec.ofNat 64 (requestedMillis deadline c)),
          timeoutNanoseconds (BitVec.ofNat 64 (requestedMillis deadline c)))⟩ ∧
      setup.readReg64 (.gpr 22) = BitVec.ofNat 64 (requestedMillis deadline c) := by
  let setup := firstPollSetup c s deadline
  obtain ⟨pre, entry, entryLen, atPoll, left⟩ := first_poll_cursor e c
  obtain ⟨steps, toTrap, setupLen, stable⟩ := ready_poll_cursor e atPoll
  obtain ⟨_, _, _, _, _, _, stack, _, _, _, diff⟩ := first_remaining e c
  have word : (Discv5.ShellNow.reference c.reply).toNat = (observedClock c.reply).encoded.toNat :=
    congrArg BitVec.toNat (observed_clock_word c.reply).symm
  rw [word] at left diff
  have args := finite_poll_arguments socket e.stackRoom stack
  change pollCall (readyPoll socket setup) = _ at args
  rw [diff] at args
  refine ⟨_, entry.append toTrap, ?_, stable, args, left⟩
  simp only [List.length_append, setupLen]
  omega

theorem second_wait_pending {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 40) (notReached : ConditionHolds .CS t.pstate = false) :
    let trap := readyPoll socket (confirmUnarmed s t)
    ∃ trace, Replay s t trace [] trap ∧
      trace.length = 13 ∧ Cursor s trap pollSlot ∧
      pollCall trap = ⟨73, localBase s + 200, 1, 0, 0, 8,
        socket.descriptor.toBitVec.truncate 32, 1, none⟩ := by
  obtain ⟨left, unarmed, bound, setup, _, timeout⟩ := confirmed_pending e start notReached
  obtain ⟨right, poll, len, trap⟩ := ready_poll_cursor e setup
  have args := infinite_poll_arguments socket (confirmUnarmed s t) timeout
  rw [setup.stack] at args
  exact ⟨_, unarmed.append poll, by simp only [List.length_append, bound, len], trap, args⟩

end Discv5.ShellReceive.ARM64.Linux
