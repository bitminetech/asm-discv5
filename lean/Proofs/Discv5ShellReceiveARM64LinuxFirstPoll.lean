import Proofs.Discv5ShellReceiveARM64LinuxPollPrep

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def afterFirstClock (c : Discv5.ShellNow.ARM64.Linux.Completion) (s : State) : State :=
  Discv5.ShellNow.ARM64.Linux.terminal c (initialClockEntry s)

def firstRemaining (c : Discv5.ShellNow.ARM64.Linux.Completion) (s : State) (deadline : UInt64) : State :=
  remainingAt (((afterFirstClock c s).writeReg64 (.gpr 9) deadline.toBitVec).advancePC)

def firstPollSetup (c : Discv5.ShellNow.ARM64.Linux.Completion) (s : State) (deadline : UInt64) : State :=
  finiteTimeout s (timeoutWords (firstRemaining c s deadline))

theorem first_remaining {table socket deadline s} (e : Entry table socket deadline s)
    (c : Discv5.ShellNow.ARM64.Linux.Completion) :
    ∃ trace, Replay s s trace [.clock c] (firstRemaining c s deadline) ∧
      trace.length ≤ 29 ∧ Frame s (firstRemaining c s deadline) ∧
      (firstRemaining c s deadline).pc = pcAt s.pc 12 ∧
      (firstRemaining c s deadline).status = .Running ∧
      (firstRemaining c s deadline).sp = localBase s ∧
      (firstRemaining c s deadline).readReg64 (.gpr 19) = (context s).base ∧
      (firstRemaining c s deadline).readReg64 (.gpr 20) = (deadlineWord s).base ∧
      (firstRemaining c s deadline).readReg64 (.gpr 21) = (eventStorage s).base ∧
      (firstRemaining c s deadline).readReg64 (.gpr 9) =
        BitVec.ofNat 64 (deadline.toNat - (Discv5.ShellNow.reference c.reply).toNat) := by
  let t := afterFirstClock c s
  let u := (t.writeReg64 (.gpr 9) deadline.toBitVec).advancePC
  obtain ⟨trace, readClock, bound, stable, ⟨resume, running, stack, calleeSaved⟩, now⟩ := first_clock e c
  have prev : t.pc = pcAt s.pc 9 := resume
  have deadlineAddress : t.readReg64 (.gpr 20) = (deadlineWord s).base := by
    exact calleeSaved 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have contextAddress : t.readReg64 (.gpr 19) = (context s).base := by
    exact calleeSaved 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eventAddress : t.readReg64 (.gpr 21) = (eventStorage s).base := by
    exact calleeSaved 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨loadTrace, load, one⟩ := deadline_load e stable running deadlineAddress (i := 9) prev 9 (by decide +kernel)
  have at10 : u.pc = pcAt s.pc 10 := by
    change t.pc + 4#64 = _
    rw [prev]
    exact pc_step (by decide)
  obtain ⟨subTrace, sub, two⟩ := retire_remaining e (t := u) stable running at10
  have at12 : (firstRemaining c s deadline).pc = pcAt s.pc 12 := by
    change u.pc + 4#64 + 4#64 = _
    rw [at10]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  have result : (firstRemaining c s deadline).readReg64 (.gpr 9) =
      BitVec.ofNat 64 (deadline.toNat - (Discv5.ShellNow.reference c.reply).toNat) := by
    change BitVec.ofNat 64 (deadline.toBitVec.toNat - (t.readReg64 .x0).toNat) = _
    change t.readReg64 .x0 = Discv5.ShellNow.reference c.reply at now
    rw [now]
    rfl
  refine ⟨_, (readClock.append load).append sub, ?_, stable, at12, running, stack,
    contextAddress, deadlineAddress, eventAddress, result⟩
  simp only [List.length_append, one, two]
  omega

private theorem timeout_setup_tail {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (pc : t.pc = pcAt s.pc 12) (running : t.status = .Running)
    (stack : t.sp = localBase s) :
    ∃ trace, Replay s t trace [] (finiteTimeout s (timeoutWords t)) ∧ trace.length ≤ 9 ∧
      Frame s (finiteTimeout s (timeoutWords t)) ∧
      (finiteTimeout s (timeoutWords t)).pc = pcAt s.pc 21 := by
  obtain ⟨wordsTrace, wordsRun, wordsLen⟩ := prepare_timeout_words e stable running pc
  have at19 : (timeoutWords t).pc = pcAt s.pc 19 := by
    change t.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [pc]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  obtain ⟨storeTrace, storeRun, storeLen, finFrame⟩ := store_timeout e (t := timeoutWords t)
    stable running stack at19
  have at21 : (finiteTimeout s (timeoutWords t)).pc = pcAt s.pc 21 := by
    change (timeoutWords t).pc + 4#64 + 4#64 = _
    rw [at19]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  refine ⟨_, wordsRun.append storeRun, ?_, finFrame, at21⟩
  simp only [List.length_append, wordsLen, storeLen]
  omega

theorem first_poll_setup {table socket deadline s} (e : Entry table socket deadline s)
    (c : Discv5.ShellNow.ARM64.Linux.Completion) :
    ∃ trace, Replay s s trace [.clock c]
      (firstPollSetup c s deadline) ∧ trace.length ≤ 38 ∧
      Frame s (firstPollSetup c s deadline) ∧
      (firstPollSetup c s deadline).pc = pcAt s.pc 21 := by
  obtain ⟨trace, prefixRun, bound, stable, pc, running, stack, _⟩ := first_remaining e c
  obtain ⟨suffix, run, len, frame, at21⟩ := timeout_setup_tail e stable pc running stack
  refine ⟨trace ++ suffix, ?_, ?_, frame, at21⟩
  · exact prefixRun.append run
  · simp only [List.length_append]
    omega

end Discv5.ShellReceive.ARM64.Linux
