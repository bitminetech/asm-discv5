import Models.Discv5HandleMessageARM64Replay
import Proofs.Discv5HandleMessageARM64Decode
import Proofs.Discv5BucketARM64Prologue

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm writeBytes_append)
open Discv5.Bucket.ARM64 (Access stack continuation saved_length savedBytes saveOrder pushed
  setupTrace saveTrace firstPushed sp_aligned savePair append_word_pair write64_bytes wordBytes
  read32_agrees offset_in)

theorem Replay.append {base stop : Address} {s m t : State} {head tail : List Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next run inside fetch _ ih => exact .next run inside fetch (ih rest)

theorem stack_pointer_nat {s : State} (entry : SaveEntry s) : (stack s).base.toNat = s.sp.toNat - 96 := by
  change (s.sp - 96#64).toNat = _
  exact BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {s : State} (entry : SaveEntry s) : (stack s).Valid := by
  change (stack s).base.toNat + 96 ≤ 2 ^ 64
  rw [stack_pointer_nat entry]
  have bound := s.sp.isLt
  omega

theorem stack_aligned {s : State} (entry : SaveEntry s) : (stack s).base.toNat % 16 = 0 := by
  rw [stack_pointer_nat entry]
  have aligned := entry.stackAligned
  have lower := entry.stackLower
  omega

theorem stack_prefix_outside {s : State} (entry : SaveEntry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) {p : Address} (outside : ¬(stack s).Contains p) :
    (s.mem.writeBytes (stack s).base bytes).cells p = s.mem.cells p := by
  apply writeBytes_outside
  rintro ⟨i, hi, rfl⟩
  exact outside (offset_in (stack_valid entry) (by change i < 96; omega))

theorem stack_grant {s : State} (entry : SaveEntry s) (bytes : List (BitVec 8)) (off w : Nat)
    (fits : off + w ≤ 96) :
    (s.mem.writeBytes (stack s).base bytes).canWrite ((stack s).base + BitVec.ofNat 64 off) w = true := by
  have outer := entry.stackWrite
  unfold Memory.canWrite at outer ⊢
  rw [writeBytes_allPerm]
  have split : 96 = off + (w + (96 - off - w)) := by omega
  rw [split, allPerm_split (p := off)] at outer
  have remaining := (Bool.and_eq_true_iff.mp outer).2
  rw [allPerm_split (p := w)] at remaining
  exact (Bool.and_eq_true_iff.mp remaining).1

theorem caller_image_after_pushes {s : State} (entry : SaveEntry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) :
    ImageLoaded s.pc (s.mem.writeBytes (stack s).base bytes) := by
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.callerImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · suffices same : (s.mem.writeBytes (stack s).base bytes).read32 (sitePC s.pc i) = s.mem.read32 (sitePC s.pc i) by
      rwa [same]
    apply read32_agrees
    intro j hj
    apply stack_prefix_outside entry size
    intro stackHit
    apply entry.stackSeparate _ stackHit
    have fit : 4 * i.val + j < (callerCode s).size := by
      change 4 * i.val + j < 356
      have := i.isLt
      omega
    have := offset_in entry.callerCodeValid fit
    change (callerCode s).Contains (s.pc + BitVec.ofNat 64 (4 * i.val + j)) at this
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem retire_at {s current next : State} (entry : SaveEntry s) (i : Site)
    (loaded : ImageLoaded s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = s.pc + BitVec.ofNat 64 (4 * i.val))
    (exec : (program s.pc).evalInst instructions[i.val]! current = next)
    (fixed : i.val ≠ 33 := by decide) :
    Replay s.pc (continuation s) current [observe current instructions[i.val]!] next := by
  have internal : current.pc ≠ continuation s := by
    intro eq
    exact entry.continuationSeparate (eq ▸ pc ▸ offset_in entry.callerCodeValid
      (show 4 * i.val < (callerCode s).size by change 4 * i.val < 356; have := i.isLt; omega))
  rw [← exec]
  exact .next running internal (by rw [pc]; exact fetch_image loaded i fixed) (.done _)

set_option maxRecDepth 5000 in
theorem initial_pair {s : State} (entry : SaveEntry s) :
    Replay s.pc (continuation s) s [⟨s.pc, none, some ((stack s).base, 16)⟩] (firstPushed s) := by
  have aligns := sp_aligned entry.stackAligned
  have first : s.mem.canWrite (s.sp - 96#64) 8 = true := by
    simpa [stack] using stack_grant entry [] 0 8 (by decide)
  have second : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true :=
    stack_grant entry [] 8 8 (by decide)
  have stepped : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
    rw [show (program s.pc).evalInst _ s = _ from
      Discv5.Bucket.ARM64.save_first s.pc s aligns first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (stack s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((stack s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (stack s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have firstFetch := retire_at entry 0 entry.callerImage entry.running (by simp) stepped
  change Replay s.pc (continuation s) s
    [⟨s.pc, none, some (s.sp + (-96#64), 16)⟩] (firstPushed s) at firstFetch
  rw [← BitVec.sub_eq_add_neg] at firstFetch
  exact firstFetch

theorem assign_fp {s : State} (entry : SaveEntry s) :
    Replay s.pc (continuation s) (firstPushed s) [⟨s.pc + 4, none, none⟩] (pushed s 1) := by
  have loaded : ImageLoaded s.pc (firstPushed s).mem :=
    caller_image_after_pushes entry (by simp [saved_length])
  have step : (program s.pc).evalInst instructions[1]! (firstPushed s) = pushed s 1 := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    rw [show (program s.pc).evalInst _ (firstPushed s) = _ from
      Discv5.Bucket.ARM64.add_imm s.pc (firstPushed s) (.gpr 29) .sp 0]
    change ((firstPushed s).writeReg64 (.gpr 29) ((stack s).base + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    change _ = _
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact retire_at entry 1 loaded entry.running rfl step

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
theorem save_next {s : State} (entry : SaveEntry s) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Replay s.pc (continuation s) (pushed s k)
      [⟨s.pc + BitVec.ofNat 64 (4 * (k + 1)), none, some ((stack s).base + BitVec.ofNat 64 (16 * k), 16)⟩]
      (pushed s (k + 1)) := by
  let i : Site := ⟨k + 1, by omega⟩
  let saved := savedBytes s k
  let a := (stack s).base + BitVec.ofNat 64 (16 * k)
  have load : ImageLoaded s.pc (pushed s k).mem :=
    caller_image_after_pushes entry (bytes := savedBytes s k) (by rw [saved_length]; omega)
  have align : (pushed s k).spAligned = true := sp_aligned (stack_aligned entry)
  have left : (pushed s k).mem.canWrite a 8 = true :=
    stack_grant entry saved (16 * k) 8 (by omega)
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite ((stack s).base + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_grant entry saved (16 * k + 8) 8 (by omega)
  have merged := append_word_pair s.mem (stack s).base saved
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change ((((s.mem.writeBytes (stack s).base (savedBytes s k)).write64
      ((stack s).base + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      ((stack s).base + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2))) =
    s.mem.writeBytes (stack s).base (savedBytes s (k + 1)) at merged
  rw [saved_length] at merged
  have executed : (program s.pc).evalInst instructions[i.val]! (pushed s k) = pushed s (k + 1) := by
    change (program s.pc).evalInst instructions[k + 1]! (pushed s k) = _
    rw [pair_decode k positive fit, show (program s.pc).evalInst _ (pushed s k) = _ from
      Discv5.Bucket.ARM64.save_offset s.pc (pushed s k) (BitVec.ofNat 64 (16*k))
        (saveOrder k).1 (saveOrder k).2 align left right]
    obtain ⟨aValue, bValue⟩ := pair_values s k positive fit
    unfold savePair
    rw [aValue, bValue]
    change ((pushed s k).setMem (((s.mem.writeBytes (stack s).base saved).write64 a
      (s.readReg64 (saveOrder k).1)).write64 (a + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have pc : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 = s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4 * (k + 1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [pushed, State.setMem, State.setPC, State.advancePC, pc]
    rfl
  have retired := retire_at entry i load entry.running rfl executed (by dsimp [i]; omega)
  change Replay s.pc (continuation s) (pushed s k) [observe (pushed s k) instructions[k + 1]!] (pushed s (k + 1)) at retired
  rw [pair_decode k positive fit] at retired
  exact retired

theorem saves {s : State} (entry : SaveEntry s) (n : Nat) (bound : n ≤ 5) :
    Replay s.pc (continuation s) (pushed s 1) (saveTrace s n) (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (save_next entry (n + 1) (by omega) (by omega))

theorem setup {s : State} (entry : SaveEntry s) :
    Replay s.pc (continuation s) s (setupTrace s) (pushed s 6) :=
  (initial_pair entry).append ((assign_fp entry).append (saves entry 5 (by decide)))

theorem setup_cursor (s : State) :
    (pushed s 6).pc = sitePC s.pc 7 ∧ (pushed s 6).sp = (stack s).base ∧
    (pushed s 6).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) ∧
    (pushed s 6).status = s.status ∧ (pushed s 6).readReg64 .x0 = s.readReg64 .x0 ∧
    (pushed s 6).readReg64 .x1 = s.readReg64 .x1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.HandleMessage.ARM64
