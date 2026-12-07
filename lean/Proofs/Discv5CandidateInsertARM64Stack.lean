import Proofs.Discv5CandidateInsertARM64Memory

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (wordBytes write64_bytes saveOrder savedBytes saved_length
  firstPushed pushed saveTrace setupTrace add_imm save_first save_offset sp_aligned savePair append_word_pair)
open Discv5.Copy.ARM64 (writeBytes_append)

set_option maxRecDepth 5000

private theorem eval_shared (base : Address) (i : Instr) (s : State) :
    (program base).evalInst i s = (Discv5.Bucket.ARM64.program base).evalInst i s := rfl

set_option maxRecDepth 5000 in
theorem initial_pair {s : State} (entry : Entry s) :
    Replay s.pc (returnPC s) s [⟨s.pc, none, some ((frame s).base, 16)⟩] (firstPushed s) := by
  have aligns := sp_aligned entry.stackAligned
  have first : s.mem.canWrite (s.sp - 96#64) 8 = true := by
    simpa only [frame, Memory.writeBytes, BitVec.add_zero] using
      frame_write entry [] (offset := 0) (width := 8) (by decide)
  have second : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true :=
    frame_write entry [] (offset := 8) (width := 8) (by decide)
  have stepped : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
    rw [eval_shared, save_first _ _ aligns first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (frame s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((frame s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (frame s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have firstFetch := retire_at entry 0 entry.callerImage entry.live (by simp [sitePC]) stepped
  change Replay s.pc (returnPC s) s
    [⟨s.pc, none, some (s.sp + (-96#64), 16)⟩] (firstPushed s) at firstFetch
  rw [← BitVec.sub_eq_add_neg] at firstFetch
  exact firstFetch

theorem assign_fp {s : State} (entry : Entry s) :
    Replay s.pc (returnPC s) (firstPushed s) [⟨s.pc + 4, none, none⟩] (pushed s 1) := by
  have loaded : ImageLoaded s.pc (firstPushed s).mem := by
    have mem : (firstPushed s).mem =
        s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (savedBytes s 1) := by
      rfl
    have base : (Discv5.Bucket.ARM64.stack s).base = (frame s).base := rfl
    rw [mem, base]
    exact caller_image_after_spills entry (by rw [saved_length]; decide)
  have step : (program s.pc).evalInst instructions[1]! (firstPushed s) = pushed s 1 := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    rw [eval_shared, add_imm]
    change ((firstPushed s).writeReg64 (.gpr 29) ((frame s).base + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    change _ = _
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact retire_at entry 1 loaded entry.live rfl step

private theorem pair_decode (k : Nat) (hk : 0 < k) (fit : k < 6) :
    instructions[k + 1]! =
      .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k))) := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 6) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
theorem save_next {s : State} (entry : Entry s) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Replay s.pc (returnPC s) (pushed s k)
      [⟨s.pc + BitVec.ofNat 64 (4 * (k + 1)), none, some ((frame s).base + BitVec.ofNat 64 (16 * k), 16)⟩]
      (pushed s (k + 1)) := by
  let i : Site := ⟨k + 1, by omega⟩
  let saved := savedBytes s k
  let a := (frame s).base + BitVec.ofNat 64 (16 * k)
  have load : ImageLoaded s.pc (pushed s k).mem :=
    caller_image_after_spills entry (saved := savedBytes s k) (by rw [saved_length]; omega)
  have aligned : (frame s).base.toNat % 16 = 0 := by
    rw [frame_base_nat entry]
    have := entry.stackLower
    have := entry.stackAligned
    omega
  have align : (pushed s k).spAligned = true := sp_aligned aligned
  have left : (pushed s k).mem.canWrite a 8 = true :=
    frame_write entry saved (offset := 16 * k) (width := 8) (by omega)
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite ((frame s).base + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_write entry saved (offset := 16 * k + 8) (width := 8) (by omega)
  have merged := append_word_pair s.mem (frame s).base saved
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change ((((s.mem.writeBytes (frame s).base (savedBytes s k)).write64
      ((frame s).base + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      ((frame s).base + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2))) =
    s.mem.writeBytes (frame s).base (savedBytes s (k + 1)) at merged
  rw [saved_length] at merged
  have executed : (program s.pc).evalInst instructions[i.val]! (pushed s k) = pushed s (k + 1) := by
    change (program s.pc).evalInst instructions[k + 1]! (pushed s k) = _
    rw [pair_decode k positive fit, eval_shared, save_offset _ _ _ _ _ align left right]
    obtain ⟨aValue, bValue⟩ := pair_values s k positive fit
    unfold savePair
    rw [aValue, bValue]
    change ((pushed s k).setMem (((s.mem.writeBytes (frame s).base saved).write64 a
      (s.readReg64 (saveOrder k).1)).write64 (a + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have pc : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 = s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4 * (k + 1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [pushed, State.setMem, State.setPC, State.advancePC, pc]
    rfl
  have retired := retire_at entry i load entry.live rfl executed
  change Replay s.pc (returnPC s) (pushed s k) [observe s.pc (pushed s k) instructions[k + 1]!] (pushed s (k + 1)) at retired
  rw [pair_decode k positive fit] at retired
  exact retired

theorem saves {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5) :
    Replay s.pc (returnPC s) (pushed s 1) (saveTrace s n) (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (save_next entry (n + 1) (by omega) (by omega))

theorem setup {s : State} (entry : Entry s) :
    Replay s.pc (returnPC s) s (setupTrace s) (pushed s 6) :=
  (initial_pair entry).append ((assign_fp entry).append (saves entry 5 (by decide)))

end Discv5.CandidateInsert.ARM64
