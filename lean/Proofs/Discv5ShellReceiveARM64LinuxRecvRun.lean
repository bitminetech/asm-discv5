import Proofs.Discv5ShellReceiveARM64LinuxRecvCursor

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

theorem retire_receive_cursor {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t receiveSlot) (number : t.readReg64 (.gpr 8) = 207)
    (buffer : t.readReg64 .x1 = (eventStorage s).base + 56)
    (sender : t.readReg64 (.gpr 4) = localBase s + 64)
    (lengthWord : t.readReg64 (.gpr 5) = localBase s + 192) (completion : ReceiveCompletion) :
    let after := returnFromTrap t completion.result (completion.memory t)
    Replay s t [.receive t.pc (receiveCall t)] [.receive (receiveCall t) completion] after ∧
      Cursor s after 54 := by
  have pc : (returnFromTrap t completion.result (completion.memory t)).pc = pcAt s.pc 54 := by
    change t.pc + 4#64 = _
    rw [start.position]
    exact pc_step (by decide)
  have loan : ReceiveLoan s t := by
    refine ⟨?_, ?_, ?_, ?_, buffer⟩
    · rw [buffer]
      exact write_loan e start.frame (r := eventStorage s) (by simp [writableRegions])
        (off := 56) (by change 56 + packetCapacity ≤ eventCapacity; decide)
    · rw [sender]
      exact local_write_loan e start.frame (off := 64) (by decide)
    · rw [lengthWord]
      exact local_read_loan e start.frame (off := 192) (by decide)
    · rw [lengthWord]
      exact local_write_loan e start.frame (off := 192) (by decide)
  exact ⟨retire_recv e start.frame start.running start.position number completion loan,
    ⟨receive_return_frame e start.frame buffer sender lengthWord completion,
      after_recv_saved e start.saved buffer sender lengthWord completion,
      start.running, start.stack, start.contextAddr, start.deadlineAddr, start.eventAddr, pc⟩⟩

def receiveRoute (s t : State) (failed : Bool) : State :=
  (checkedErrno t).setPC (pcAt s.pc (if failed then 75 else 56))

theorem dispatch_receive {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 54) (failed : Bool)
    (carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = failed) :
    ∃ trace, Replay s t trace [] (receiveRoute s t failed) ∧
      trace.length = 2 ∧ Cursor s (receiveRoute s t failed) (if failed then 75 else 56) := by
  obtain ⟨front, check, one⟩ := check_errno e start.frame start.running start.position (by decide +kernel)
  have at55 : (checkedErrno t).pc = pcAt s.pc 55 := by
    change t.pc + 4#64 = _
    rw [start.position]
    exact pc_step (by decide)
  have branch : conditionDest (checkedErrno t) .CS 80 =
      pcAt s.pc (if failed then 75 else 56) := by
    unfold conditionDest
    change (if (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c then
      (checkedErrno t).pc + 80 else (checkedErrno t).pc + 4) = _
    rw [at55, carry]
    cases failed
    · exact pc_step (by decide)
    · simp only [if_true, pcAt, BitVec.add_assoc]
      rfl
  obtain ⟨back, jump, len⟩ := conditional e (t := checkedErrno t)
    start.frame start.running at55 .CS 80 (by decide +kernel) branch
  exact ⟨_, check.append jump, by simp only [List.length_append, one, len],
    ⟨start.frame, start.saved, start.running, start.stack, start.contextAddr, start.deadlineAddr,
      start.eventAddr, rfl⟩⟩

theorem recv_to_endpoint {table socket deadline s t} (e : Entry table socket deadline s) (start : Cursor s t 56) :
    ∃ trace u, Replay s t trace [] u ∧
      trace.length ≤ 30 ∧ Cursor s u 60 ∧ u.readReg64 (.gpr 22) = t.readReg64 .x0 ∧
      Discv5.ShellEndpoint.ARM64.Result .linux (atEndpoint s t) u ∧
      Discv5.ShellEndpoint.ARM64.Frame (atEndpoint s t) u := by
  obtain ⟨trace, u, path, len, ⟨running, resume, stack, regs⟩, result, frame, nativeTrace, child⟩ :=
    endpoint_run e start.frame start.running start.stack start.eventAddr start.position
  obtain ⟨stable, keep⟩ := endpoint_caller_frame e start.frame start.running start.stack start.eventAddr child
  have context : u.readReg64 (.gpr 19) = (context s).base :=
    (regs 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.contextAddr
  have deadlineAddr : u.readReg64 (.gpr 20) = (deadlineWord s).base :=
    (regs 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.deadlineAddr
  have event : u.readReg64 (.gpr 21) = (eventStorage s).base :=
    (regs 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.eventAddr
  have size : u.readReg64 (.gpr 22) = t.readReg64 .x0 :=
    regs 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨trace, u, path, len, ⟨stable, keep start.saved, running, stack.trans start.stack,
    context, deadlineAddr, event, resume⟩, size, result, frame⟩

end Discv5.ShellReceive.ARM64.Linux
