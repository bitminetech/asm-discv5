import Proofs.Discv5ShellReceiveARM64LinuxCursor

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

theorem ready_poll_cursor {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 21) :
    ∃ trace, Replay s t trace [] (readyPoll socket t) ∧
      trace.length = 9 ∧ Cursor s (readyPoll socket t) pollSlot := by
  obtain ⟨trace, steps, len, frame, pc⟩ :=
    setup_poll e start.frame start.running start.stack start.contextAddr start.position
  have fd : Saved s (pollFd socket t) := by
    have descriptor : Saved s (pollDescriptor socket t) := saved_same_memory rfl start.saved
    have next := saved_local32 descriptor (off := 200) (by decide) (by decide)
      ((pollDescriptor socket t).readReg32 (.gpr 9))
    apply saved_same_memory (safe := next)
    change (pollDescriptor socket t).mem.write32 (localBase s + 200#64)
      ((pollDescriptor socket t).readReg32 (.gpr 9)) =
      (pollDescriptor socket t).mem.write32 (t.sp + 200#64) ((pollDescriptor socket t).readReg32 (.gpr 9))
    rw [start.stack]
  have bits : Saved s (pollRecord socket t) := by
    have ready : Saved s (pollIn socket t) := saved_same_memory rfl fd
    have next := saved_local32 ready (off := 204) (by decide) (by decide) 1
    apply saved_same_memory (safe := next)
    change (pollIn socket t).mem.write32 (localBase s + 204#64) 1 =
      (pollIn socket t).mem.write32 (t.sp + 204#64) 1
    rw [start.stack]
  exact ⟨trace, steps, len, ⟨frame, saved_same_memory rfl bits, start.running,
    start.stack, start.contextAddr, start.deadlineAddr, start.eventAddr, pc⟩⟩

private theorem same_saved_at_revents {s : State} (m : Memory) (bits : BitVec 16) :
    ∀ i < 64, (m.write16 (localBase s + 206) bits).cells (localBase s + BitVec.ofNat 64 i) =
      m.cells (localBase s + BitVec.ofNat 64 i) := by
  intro i fit
  have bytes : m.write16 (localBase s + 206) bits =
      m.writeBytes (localBase s + 206) [bits.extractLsb' 0 8, bits.extractLsb' 8 8] := by
    unfold Memory.write16 Memory.writeBytes
    rw [BitVec.add_zero]
    rfl
  rw [bytes]
  apply Discv5.Copy.ARM64.writeBytes_outside
  exact saved_not_scratch (off := 206) (width := 2) fit (by decide) (by decide)

theorem after_poll_saved {s t : State} (saved : Saved s t)
    (record : t.readReg64 .x0 = localBase s + (200 : Address))
    (interval : t.readReg64 .x2 = 0 ∨ t.readReg64 .x2 = localBase s + (208 : Address))
    (completion : PollCompletion) :
    Saved s (returnFromTrap t completion.result (completion.memory t)) := by
  let updated := completion.revents.elim t.mem fun bits => t.mem.write16 (localBase s + 206) bits
  have revents : Saved s (t.setMem updated) := by
    cases returned : completion.revents with
    | none =>
      exact saved_same_memory (by simp [updated, returned, State.setMem]) saved
    | some bits =>
      apply saved_after saved
      intro i fit
      change updated.cells _ = _
      simp only [updated, returned, Option.elim]
      exact same_saved_at_revents t.mem bits i fit
  have memory := show completion.memory t =
      (if t.readReg64 .x2 = 0 then updated else
        completion.residual.elim updated fun (seconds, nanos) =>
          (updated.write64 (t.readReg64 .x2) seconds).write64 (t.readReg64 .x2 + 8) nanos) from by
    unfold PollCompletion.memory updated
    rw [record, BitVec.add_assoc]
    rfl
  by_cases noTimer : t.readReg64 .x2 = 0
  · exact saved_same_memory (by simp only [returnFromTrap, State.advancePC, State.setMem,
      State.writeReg64, memory, noTimer, if_true]) revents
  have timer := interval.resolve_left noTimer
  have nonnull : localBase s + (208 : Address) ≠ 0 := fun empty => noTimer (timer.trans empty)
  cases returned : completion.residual with
  | none =>
    exact saved_same_memory (by simp only [returnFromTrap, State.advancePC, State.setMem,
      State.writeReg64, memory, if_neg noTimer, returned, Option.elim]) revents
  | some pair =>
    obtain ⟨seconds, nanos⟩ := pair
    have lo := saved_local64 revents (off := 208) (by decide) (by decide) seconds
    have hi := saved_local64 lo (off := 216) (by decide) (by decide) nanos
    apply saved_same_memory (safe := hi)
    simp only [returnFromTrap, State.advancePC, State.setMem, State.writeReg64, memory,
      if_neg nonnull, returned, Option.elim, timer, BitVec.add_assoc]
    rfl

theorem retire_poll_cursor {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t pollSlot) (number : t.readReg64 (.gpr 8) = 73)
    (record : t.readReg64 .x0 = localBase s + (200 : Address))
    (interval : t.readReg64 .x2 = 0 ∨ t.readReg64 .x2 = localBase s + (208 : Address))
    (completion : PollCompletion) :
    let next := returnFromTrap t completion.result (completion.memory t)
    Replay s t [.poll t.pc (pollCall t)] [.poll (pollCall t) completion] next ∧
      Cursor s next 31 := by
  have pc : (returnFromTrap t completion.result (completion.memory t)).pc = pcAt s.pc 31 := by
    change t.pc + 4#64 = _
    rw [start.position]
    exact pc_step (by decide)
  have loan : PollLoan s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [record]
      exact local_read_loan e start.frame (off := 200) (by decide)
    · rw [record, BitVec.add_assoc]
      exact local_write_loan e start.frame (off := 206) (by decide)
    · intro armed
      rw [interval.resolve_left armed]
      exact ⟨local_read_loan e start.frame (off := 208) (by decide),
        local_write_loan e start.frame (off := 208) (by decide)⟩
  exact ⟨retire_poll e start.frame start.running start.position number completion loan,
    ⟨poll_return_frame e start.frame record interval completion,
      after_poll_saved start.saved record interval completion,
      start.running, start.stack, start.contextAddr, start.deadlineAddr, start.eventAddr, pc⟩⟩

end Discv5.ShellReceive.ARM64.Linux
