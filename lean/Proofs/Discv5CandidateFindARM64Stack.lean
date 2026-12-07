import Proofs.Discv5CandidateFindARM64
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline

set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
open Discv5.Zero.ARM64 (Within allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm writeBytes_append writeBytes_readable)
open Discv5.Bucket.ARM64 (offset_in read32_agrees wordBytes write64_bytes saveOrder savedBytes saved_length
  firstPushed pushed saveTrace setupTrace add_imm save_first save_offset sp_aligned savePair append_word_pair
  read_from_byte_grants write_bytes_preserves_read)

theorem eval_shared (base : Address) (i : Instr) (s : State) :
    (program base).evalInst i s = (Discv5.Bucket.ARM64.program base).evalInst i s := rfl

theorem stack_pointer_nat {s : State} (entry : Entry s) : (stack s).base.toNat = s.sp.toNat - 96 := by
  change (s.sp - 96#64).toNat = _
  exact BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {s : State} (entry : Entry s) : (stack s).Valid := by
  change (stack s).base.toNat + 96 ≤ 2 ^ 64
  rw [stack_pointer_nat entry]
  have bound := s.sp.isLt
  omega

theorem stack_aligned {s : State} (entry : Entry s) : (stack s).base.toNat % 16 = 0 := by
  rw [stack_pointer_nat entry]
  have aligned := entry.stackAligned
  have lower := entry.stackLower
  omega

theorem stack_prefix_outside {s : State} (entry : Entry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) {p : Address} (outside : ¬(stack s).Contains p) :
    (s.mem.writeBytes (stack s).base bytes).cells p = s.mem.cells p := by
  apply writeBytes_outside
  rintro ⟨i, hi, rfl⟩
  exact outside (offset_in (stack_valid entry) (by change i < 96; omega))

theorem stack_grant {s : State} (entry : Entry s) (bytes : List (BitVec 8)) (off w : Nat)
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

theorem callee_image_after_pushes {s : State} (entry : Entry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) :
    Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) (s.mem.writeBytes (stack s).base bytes) := by
  intro i inside
  obtain ⟨align, exec, encoded⟩ := entry.calleeImage i inside
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry size
    intro stackHit
    refine entry.stackCallee _ ?_ stackHit
    have fit : 4 * i + j < (calleeCode s).size := by
      change 4 * i + j < 44
      change i < 11 at inside
      omega
    have := offset_in entry.calleeValid fit
    change (calleeCode s).Contains (target s.pc + BitVec.ofNat 64 (4 * i + j)) at this
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem caller_image_after_pushes {s : State} (entry : Entry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) :
    ImageLoaded s.pc (s.mem.writeBytes (stack s).base bytes) := by
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.callerImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry size
    intro stackHit
    refine entry.stackCaller _ ?_ stackHit
    have fit : 4 * i.val + j < (callerCode s).size := by
      change 4 * i.val + j < 132
      have := i.isLt
      omega
    have := offset_in entry.callerValid fit
    change (callerCode s).Contains (s.pc + BitVec.ofNat 64 (4 * i.val + j)) at this
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem retire_at {s current next : State} (entry : Entry s) (i : Site)
    (loaded : ImageLoaded s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = s.pc + BitVec.ofNat 64 (4 * i.val))
    (exec : (program s.pc).evalInst instructions[i.val]! current = next) :
    Replay s.pc (returnPC s) current [observe current instructions[i.val]!] next := by
  have internal : current.pc ≠ returnPC s := by
    intro eq
    have inside : (callerCode s).Contains (s.pc + BitVec.ofNat 64 (4 * i.val)) :=
      offset_in entry.callerValid (by change 4 * i.val < 132; have := i.isLt; omega)
    exact entry.returnOutside.1 ((pc.symm.trans eq) ▸ inside)
  rw [← exec]
  exact .next running internal (by rw [pc]; exact fetch_image loaded i) (.done _)

set_option maxRecDepth 5000 in
theorem initial_pair {s : State} (entry : Entry s) :
    Replay s.pc (returnPC s) s [⟨s.pc, none, some ((stack s).base, 16)⟩] (firstPushed s) := by
  have aligns := sp_aligned entry.stackAligned
  have first : s.mem.canWrite (s.sp - 96#64) 8 = true := by
    simpa [stack] using stack_grant entry [] 0 8 (by decide)
  have second : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true :=
    stack_grant entry [] 8 8 (by decide)
  have stepped : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
    rw [eval_shared, save_first _ _ aligns first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (stack s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((stack s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (stack s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have firstFetch := retire_at entry 0 entry.callerImage entry.running (by simp) stepped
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
    have base : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
    rw [mem, base]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have step : (program s.pc).evalInst instructions[1]! (firstPushed s) = pushed s 1 := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    rw [eval_shared, add_imm]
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
theorem save_next {s : State} (entry : Entry s) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Replay s.pc (returnPC s) (pushed s k)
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
    rw [pair_decode k positive fit, eval_shared, save_offset _ _ _ _ _ align left right]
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
  have retired := retire_at entry i load entry.running rfl executed
  change Replay s.pc (returnPC s) (pushed s k) [observe (pushed s k) instructions[k + 1]!] (pushed s (k + 1)) at retired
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

theorem saved_readable {s : State} (entry : Entry s) (n : Nat) {k : Nat} (inside : k < 12) :
    (s.mem.writeBytes (stack s).base (savedBytes s n)).canRead (Discv5.Bucket.ARM64.slot (stack s).base k) 8 = true := by
  apply write_bytes_preserves_read
  apply read_from_byte_grants
  intro i hi
  rw [Discv5.Bucket.ARM64.slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead (8 * k + i) (by omega)

end Discv5.CandidateFind.ARM64
