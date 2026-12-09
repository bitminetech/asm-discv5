import Proofs.Discv5ShellClockARM64WindowsReplay
import Proofs.Discv5SendPacketARM64Stack

namespace Discv5.ShellClock.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
open Discv5.Zero.ARM64 (allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_append writeBytes_outside)
open Discv5.Bucket.ARM64 (wordBytes write64_bytes saveOrder savedBytes saved_length
  add_imm sp_aligned savePair offset_in read32_agrees save_offset append_word_pair)

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def firstPushed (s : State) : State :=
  ((s.setMem (s.mem.writeBytes (frame s).base (savedBytes s 1))).writeReg64 .sp (frame s).base).advancePC

def pushed (s : State) (n : Nat) : State :=
  let withStack := (s.setMem (s.mem.writeBytes (frame s).base (savedBytes s n))).writeReg64 .sp (frame s).base
  (withStack.writeReg64 (.gpr 29) (frame s).base).setPC (s.pc + BitVec.ofNat 64 (4 * (n + 1)))

theorem stack_grant {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (bytes : List (BitVec 8)) (off w : Nat)
    (fits : off + w ≤ 64) :
    (s.mem.writeBytes (frame s).base bytes).canWrite ((frame s).base + BitVec.ofNat 64 off) w = true := by
  have outer : s.mem.canWrite (frame s).base 64 = true := entry.frameWrite
  unfold Memory.canWrite at outer ⊢
  rw [writeBytes_allPerm]
  have split : 64 = off + (w + (64 - off - w)) := by omega
  rw [split, allPerm_split (p := off)] at outer
  have remaining := (Bool.and_eq_true_iff.mp outer).2
  rw [allPerm_split (p := w)] at remaining
  exact (Bool.and_eq_true_iff.mp remaining).1

theorem stack_prefix_outside {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 64) {p : Address} (outside : ¬(frame s).Contains p) :
    (s.mem.writeBytes (frame s).base bytes).cells p = s.mem.cells p := by
  apply writeBytes_outside
  rintro ⟨i, hi, rfl⟩
  exact outside (offset_in entry.frameValid (by change i < 64; omega))

theorem caller_image_after_pushes {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 64) : Loaded words s.pc (s.mem.writeBytes (frame s).base bytes) := by
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.main i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry size
    intro stackHit
    refine (entry.stable (frame s) (by simp)).1 _ ?_ stackHit
    have fit : 4 * i.val + j < (code s).size := by
      change 4 * i.val + j < 92
      have := i.isLt
      simp only [words, List.length_cons, List.length_nil] at this
      omega
    have within := offset_in entry.codeValid fit
    change (code s).Contains (s.pc + BitVec.ofNat 64 (4 * i.val + j)) at within
    simpa only [Discv5.ShellNow.ARM64.System.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using within

private theorem save_first_64 (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp - 64#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 64#64 + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64))) s =
      ((savePair s (s.sp - 64#64) (.gpr 29) .lr).writeReg64 .sp (s.sp - 64#64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-64#64)) 8 && s.mem.canWrite (s.sp + (-64#64) + 8) 8) then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, left, right]
  change ((savePair s (s.sp + (-64#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-64#64))).advancePC = _
  rw [← BitVec.sub_eq_add_neg]

theorem initial_pair {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion) :
    Replay s.pc (continuation s) rngAPI (destination s) reply s [⟨s.pc, none, some ((frame s).base, 16), none⟩] (firstPushed s) := by
  have aligns := sp_aligned entry.stackAligned
  have first : s.mem.canWrite (s.sp - 64#64) 8 = true := by
    simpa [frame] using stack_grant entry [] 0 8 (by decide)
  have second : s.mem.canWrite (s.sp - 64#64 + 8) 8 = true :=
    stack_grant entry [] 8 8 (by decide)
  have stepped : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64))) s = _
    rw [save_first_64 _ _ aligns first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (frame s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((frame s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (frame s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have firstFetch := retire reply entry ⟨0, by decide⟩ entry.main entry.running ((BitVec.add_zero _).symm) stepped
  change Replay s.pc (continuation s) rngAPI (destination s) reply s
    [⟨s.pc, none, some (s.sp + (-64#64), 16), none⟩] (firstPushed s) at firstFetch
  rw [← BitVec.sub_eq_add_neg] at firstFetch
  exact firstFetch

theorem assign_fp {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion) :
    Replay s.pc (continuation s) rngAPI (destination s) reply (firstPushed s) [⟨s.pc + 4, none, none, none⟩] (pushed s 1) := by
  have loaded : Loaded words s.pc (firstPushed s).mem := by
    change Loaded words s.pc (s.mem.writeBytes (frame s).base (savedBytes s 1))
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have step : (program s.pc).evalInst instructions[1]! (firstPushed s) = pushed s 1 := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    rw [add_imm]
    change ((firstPushed s).writeReg64 (.gpr 29) ((frame s).base + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact retire reply entry ⟨1, by decide⟩ loaded entry.running rfl step

theorem frame_aligned {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) : (frame s).base.toNat % 16 = 0 := by
  change (s.sp - 64#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ s.sp.toNat; have := entry.stackRoom; omega)]
  change (s.sp.toNat - 64) % 16 = 0
  have aligned := entry.stackAligned
  have room := entry.stackRoom
  omega

private theorem pair_decode (k : Nat) (hk : 0 < k) (fit : k < 4) :
    instructions[k + 1]! =
      .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k))) := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases one with rfl | rfl | rfl <;> rfl

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 4) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases one with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
theorem save_next {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion) (k : Nat) (positive : 0 < k) (fit : k < 4) :
    Replay s.pc (continuation s) rngAPI (destination s) reply (pushed s k)
      [⟨s.pc + BitVec.ofNat 64 (4 * (k + 1)), none, some ((frame s).base + BitVec.ofNat 64 (16 * k), 16), none⟩]
      (pushed s (k + 1)) := by
  let i : Fin 23 := ⟨k + 1, by omega⟩
  let saved := savedBytes s k
  let a := (frame s).base + BitVec.ofNat 64 (16 * k)
  have load : Loaded words s.pc (pushed s k).mem :=
    caller_image_after_pushes entry (bytes := savedBytes s k) (by rw [saved_length]; omega)
  have align : (pushed s k).spAligned = true := sp_aligned (frame_aligned entry)
  have left : (pushed s k).mem.canWrite a 8 = true :=
    stack_grant entry saved (16 * k) 8 (by omega)
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite ((frame s).base + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_grant entry saved (16 * k + 8) 8 (by omega)
  have merged := append_word_pair s.mem (frame s).base saved
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change ((((s.mem.writeBytes (frame s).base (savedBytes s k)).write64
      ((frame s).base + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      ((frame s).base + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2))) =
    s.mem.writeBytes (frame s).base (savedBytes s (k + 1)) at merged
  rw [saved_length] at merged
  have executed : (program s.pc).evalInst instructions[i.val]! (pushed s k) = pushed s (k + 1) := by
    change (program s.pc).evalInst instructions[k + 1]! (pushed s k) = _
    rw [pair_decode k positive fit]
    change (Discv5.Bucket.ARM64.program s.pc).evalInst
      (.stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))) (pushed s k) = _
    rw [save_offset _ _ _ _ _ align left right]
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
  have retired := retire reply entry i load entry.running rfl executed
  change Replay s.pc (continuation s) rngAPI (destination s) reply (pushed s k) [observe (pushed s k) instructions[k + 1]!] (pushed s (k + 1)) at retired
  rw [pair_decode k positive fit] at retired
  exact retired


def saveTrace (s : State) : Nat → List Observation
  | 0 => []
  | n + 1 => saveTrace s n ++
    [⟨s.pc + BitVec.ofNat 64 (4 * (n + 2)), none,
      some ((frame s).base + BitVec.ofNat 64 (16 * (n + 1)), 16), none⟩]

def setupTrace (s : State) : List Observation :=
  [⟨s.pc, none, some ((frame s).base, 16), none⟩, ⟨s.pc + 4, none, none, none⟩] ++ saveTrace s 3

theorem saves {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion) (n : Nat) (bound : n ≤ 3) :
    Replay s.pc (continuation s) rngAPI (destination s) reply (pushed s 1) (saveTrace s n) (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (save_next entry reply (n + 1) (by omega) (by omega))

theorem setup {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion) :
    Replay s.pc (continuation s) rngAPI (destination s) reply s (setupTrace s) (pushed s 4) :=
  (initial_pair entry reply).append ((assign_fp entry reply).append (saves entry reply 3 (by decide)))

end Discv5.ShellClock.ARM64.Windows
