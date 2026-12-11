import Proofs.Discv5ShellReceiveARM64LinuxPollCursor

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def pollRoute (s t : State) (reply : PollReply) : Slot × State :=
  match reply with
  | .failed _ => (75, pollErrorArm s.pc t)
  | .signaled _ => (44, pollDeliveryArm s.pc t)
  | .timedOut =>
    if t.readReg64 (.gpr 22) = 0 then (76, pollExpiredArm s.pc t) else (36, pollConfirmArm s.pc t)

theorem dispatch_poll {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 31) (completion : PollCompletion) (interval : Interval)
    (raw : t.readReg64 .x0 = completion.result)
    (valid : completion.reply.Valid .linux ⟨socket, interval⟩) :
    let route := pollRoute s t completion.reply
    ∃ trace, Replay s t trace [] route.2 ∧
      trace.length ≤ 5 ∧ Cursor s route.2 route.1 := by
  cases reply : completion.reply with
  | failed errno =>
    have result : t.readReg64 .x0 = -(BitVec.ofNat 64 errno.toNat) := by
      simpa only [PollCompletion.result, reply] using raw
    have ok : validError .linux errno := by simpa only [reply, PollReply.Valid] using valid
    have carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = true := by
      rw [result]
      exact errno_positive ok.1 ok.2
    obtain ⟨trace, run, len⟩ := poll_error_check e start.frame start.running start.position carry
    exact ⟨trace, run, by omega, ⟨start.frame, start.saved, start.running, start.stack,
      start.contextAddr, start.deadlineAddr, start.eventAddr, rfl⟩⟩
  | signaled bits =>
    have result : t.readReg64 .x0 = 1 := by simpa only [PollCompletion.result, reply] using raw
    have carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = false := by
      rw [result]
      exact errno_clear (n := 1) (by decide)
    obtain ⟨front, run, l₁⟩ := poll_accept_check e start.frame start.running start.position carry
    obtain ⟨back, branch, l₂⟩ := poll_when_ready e start.frame start.running result
    exact ⟨_, run.append branch, by simp only [List.length_append, l₁, l₂]; decide,
      ⟨start.frame, start.saved, start.running, start.stack, start.contextAddr,
        start.deadlineAddr, start.eventAddr, rfl⟩⟩
  | timedOut =>
    have result : t.readReg64 .x0 = 0 := by simpa only [PollCompletion.result, reply] using raw
    have carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = false := by
      rw [result]
      exact errno_clear (n := 0) (by decide)
    obtain ⟨front, run, l₁⟩ := poll_accept_check e start.frame start.running start.position carry
    obtain ⟨check, branch, l₂⟩ := poll_when_zero e start.frame start.running result
    by_cases expired : t.readReg64 (.gpr 22) = 0
    · rw [pollRoute, if_pos expired]
      obtain ⟨back, idle, l₃⟩ := poll_zero_deadline e start.frame start.running expired
      exact ⟨_, (run.append branch).append idle, by simp only [List.length_append, l₁, l₂, l₃]; decide,
        ⟨start.frame, start.saved, start.running, start.stack, start.contextAddr,
          start.deadlineAddr, start.eventAddr, rfl⟩⟩
    · rw [pollRoute, if_neg expired]
      obtain ⟨back, confirm, l₃⟩ := poll_recheck_deadline e start.frame start.running expired
      exact ⟨_, (run.append branch).append confirm, by simp only [List.length_append, l₁, l₂, l₃]; decide,
        ⟨start.frame, start.saved, start.running, start.stack, start.contextAddr,
          start.deadlineAddr, start.eventAddr, rfl⟩⟩

end Discv5.ShellReceive.ARM64.Linux
