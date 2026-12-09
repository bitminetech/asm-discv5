import Proofs.Discv5ShellClockARM64LinuxPublic

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem child_frame_outside {s child : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) : FramePreserved s child := by
  intro a outside
  have childOutside : ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 16 a := by
    rintro ⟨i, hi, eq⟩
    apply outside
    right; left
    rw [eq]
    exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
  have stackOutside : ¬ (frame s).Contains a := fun h => outside (Or.inl h)
  rw [(child_frame entry clock done).1 a childOutside, child_memory]
  exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) stackOutside

theorem positive_frame {s child : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) (random : RandomReply)
    {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    FramePreserved s (returnState (exitStart s child random)) := by
  intro a outside
  have tickOutside : ¬ (tick s).Contains a := fun h => outside (Or.inr (Or.inr h))
  have randomOutside : ¬ Discv5.ShellSockaddr.ARM64.Within (destination s + 8#64) 32 a := by
    rintro ⟨i, hi, eq⟩
    apply tickOutside
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply Discv5.Bucket.ARM64.offset_in entry.tickValid
    change 8 + i < 40
    omega
  have timeOutside : ¬ Discv5.ShellSockaddr.ARM64.Within (destination s) 8 a := by
    rintro ⟨i, hi, eq⟩
    apply tickOutside
    rw [eq]
    apply Discv5.Bucket.ARM64.offset_in entry.tickValid
    change i < 40
    omega
  have ptr := ready_pointer abi
  have ptr19 := (child_saved_registers abi).2.1
  change (exitStart s child random).mem.cells a = s.mem.cells a
  rw [exit_memory]
  change (randomMemory random (readyRandom s child).mem ((readyRandom s child).readReg64 .x0)).cells a = _
  rw [ptr, (random_memory_frame random _ _).1 a randomOutside]
  change (child.mem.write64 (child.readReg64 (.gpr 19)) (child.readReg64 .x0)).cells a = _
  rw [ptr19, Discv5.Bucket.ARM64.write64_outside _ _ _ _ timeOutside]
  exact child_frame_outside entry clock done a outside

theorem universal_frame (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {trace : Transcript} (run : Completed s clock random t trace) : FramePreserved s t := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, _, before, after, bound⟩ :=
      clock_zero_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    intro a outside
    change child.mem.cells a = s.mem.cells a
    exact child_frame_outside entry clock done a outside
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, _, bound, before, childTrace, after⟩ :=
      positive_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    exact positive_frame entry clock random done abi

end Discv5.ShellClock.ARM64.Linux
