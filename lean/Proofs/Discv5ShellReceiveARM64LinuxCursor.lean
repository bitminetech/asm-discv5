import Proofs.Discv5ShellReceiveARM64LinuxReturn

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

structure Cursor (s t : State) (slot : Slot) : Prop where
  frame : Frame s t
  saved : Saved s t
  running : t.status = .Running
  stack : t.sp = localBase s
  contextAddr : t.readReg64 (.gpr 19) = (context s).base
  deadlineAddr : t.readReg64 (.gpr 20) = (deadlineWord s).base
  eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base
  position : t.pc = pcAt s.pc slot

private theorem first_clock_saved (s : State) (c : Completion) :
    Saved s (afterFirstClock c s) := by
  have keep := Discv5.ShellNow.ARM64.Linux.terminal_frame c (initialClockEntry s)
  have buffer : Discv5.ShellNow.ARM64.Linux.buffer (initialClockEntry s) = (frame s).base := by
    change localBase s - 16#64 = s.sp - 240#64
    unfold localBase
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [buffer] at keep
  exact saved_clock (saved := show Saved s (initialClockEntry s) from saved_parked s) keep.1

private theorem first_remaining_saved {deadline : UInt64} {s : State}
    (c : Completion) : Saved s (firstRemaining c s deadline) :=
  saved_same_memory rfl (first_clock_saved s c)

private theorem finite_timeout_saved {s t : State} (saved : Saved s t) :
    Saved s (finiteTimeout s (timeoutWords t)) := by
  let words := timeoutWords t
  have wordsSaved : Saved s words := saved_same_memory rfl saved
  have low := saved_local64 (t := words) wordsSaved (off := 208) (by decide) (by decide)
    (words.readReg64 (.gpr 11))
  let mid := words.setMem (words.mem.write64 (localBase s + 208) (words.readReg64 (.gpr 11)))
  have high := saved_local64 (t := mid) low (off := 216) (by decide) (by decide)
    (words.readReg64 (.gpr 12))
  exact saved_same_memory (by simp only [storedTimeout, finiteTimeout, mid, State.setMem,
      State.advancePC, State.writeReg64, BitVec.add_assoc]; rfl) high

private theorem finite_timeout_cursor {s t : State}
    (stable : Frame s (finiteTimeout s (timeoutWords t)))
    (at21 : (finiteTimeout s (timeoutWords t)).pc = pcAt s.pc 21)
    (saved : Saved s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (ctx : t.readReg64 (.gpr 19) = (context s).base)
    (deadline : t.readReg64 (.gpr 20) = (deadlineWord s).base)
    (evt : t.readReg64 (.gpr 21) = (eventStorage s).base) :
    Cursor s (finiteTimeout s (timeoutWords t)) 21 :=
  ⟨stable, finite_timeout_saved saved, running, stack, ctx, deadline, evt, at21⟩

private theorem finite_timeout_remaining (s t : State) :
    (finiteTimeout s (timeoutWords t)).readReg64 (.gpr 22) = t.readReg64 (.gpr 9) := rfl

theorem first_poll_cursor {table socket deadline s} (e : Entry table socket deadline s) (c : Completion) :
    ∃ trace, Replay s s trace [.clock c] (firstPollSetup c s deadline) ∧
      trace.length ≤ 38 ∧ Cursor s (firstPollSetup c s deadline) 21 ∧
      (firstPollSetup c s deadline).readReg64 (.gpr 22) =
        BitVec.ofNat 64 (deadline.toNat - (Discv5.ShellNow.reference c.reply).toNat) := by
  obtain ⟨trace, steps, bound, stable, at21⟩ := first_poll_setup e c
  obtain ⟨_, _, _, _, _, running, stack, ctx, deadlineAddr, evt, left⟩ := first_remaining e c
  refine ⟨trace, steps, bound, ?_, ?_⟩
  · exact finite_timeout_cursor stable at21 (first_remaining_saved c) running stack ctx deadlineAddr evt
  · exact (finite_timeout_remaining s (firstRemaining c s deadline)).trans left

end Discv5.ShellReceive.ARM64.Linux
