import Proofs.Discv5ActionARM64Memory
import Proofs.Discv5BucketARM64Prologue

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (savePair saveOrder firstPushed pushed savedBytes saved_length sp_aligned save_first
  add_imm save_offset append_word_pair write64_bytes wordBytes offset_in read64_bytes)
open Discv5.Copy.ARM64 (writeBytes_append readBytes_outside)

theorem pushes_frame {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (bound : n ≤ 6) :
    MemoryFrame s (s.mem.writeBytes (frame s).base (savedBytes s n)) := by
  apply (MemoryFrame.refl s).write
  intro i hi
  rw [saved_length] at hi
  exact .inl (offset_in (stack_ok entry) (by change i < 96; omega))

theorem pushed_frame {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (bound : n ≤ 6) :
    MemoryFrame s (pushed s n).mem := by
  have memory : (pushed s n).mem = s.mem.writeBytes (frame s).base (savedBytes s n) := by
    simp only [pushed, frame, Discv5.Bucket.ARM64.stack, State.setMem, State.setPC, State.writeReg64] <;> rfl
  rw [memory]
  exact pushes_frame entry n bound

private theorem initial_pair {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) s [⟨s.pc, none, some ((frame s).base, 16)⟩] (firstPushed s) := by
  have first : s.mem.canWrite (s.sp - 96#64) 8 = true := by
    simpa [frame] using (MemoryFrame.refl s).stack_write entry 0 8 (by decide)
  have second : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true :=
    (MemoryFrame.refl s).stack_write entry 8 8 (by decide)
  have stepped : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
    rw [save_first _ _ (sp_aligned entry.stackAligned) first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (frame s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((frame s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (frame s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have started : s.pc = sitePC s.pc 0 := BitVec.add_zero _ |>.symm
  have firstFetch := call_site entry 0 entry.callerImage entry.running started stepped
  change Replay s.pc (continuation s) s [⟨s.pc, none, some (s.sp + (-96#64), 16)⟩] (firstPushed s) at firstFetch
  rw [← BitVec.sub_eq_add_neg] at firstFetch
  exact firstFetch

set_option maxHeartbeats 1200000 in
private theorem assign_fp {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) (firstPushed s) [⟨s.pc + 4, none, none⟩] (pushed s 1) := by
  have memory : (firstPushed s).mem = s.mem.writeBytes (frame s).base (savedBytes s 1) := by
    simp only [firstPushed, frame, Discv5.Bucket.ARM64.stack, State.setMem,
      State.advancePC, State.writeReg64] <;> rfl
  have load : ImageLoaded s.pc (firstPushed s).mem := by
    rw [memory]
    exact (pushes_frame entry 1 (by decide)).caller_image entry
  have step : (program s.pc).evalInst instructions[1]! (firstPushed s) = pushed s 1 := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (firstPushed s) = _
    rw [add_imm]
    change ((firstPushed s).writeReg64 (.gpr 29) ((frame s).base + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact call_site entry 1 load entry.running rfl step

private theorem pair_decode (k : Nat) (hk : 0 < k) (fit : k < 6) :
    instructions[k + 1]! = .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k))) := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 6) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
private theorem save_next {actual : Nat} {s : State} (entry : Entry actual s) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Replay s.pc (continuation s) (pushed s k)
      [⟨sitePC s.pc (k + 1), none, some ((frame s).base + BitVec.ofNat 64 (16 * k), 16)⟩] (pushed s (k + 1)) := by
  let i : Fin 35 := ⟨k + 1, by omega⟩
  let bytes := savedBytes s k
  let addr := (frame s).base + BitVec.ofNat 64 (16 * k)
  have stable : MemoryFrame s (pushed s k).mem := pushes_frame entry k (by omega)
  have loaded := stable.caller_image entry
  have aligned : (pushed s k).spAligned = true := sp_aligned (stack_aligned entry)
  have left : (pushed s k).mem.canWrite addr 8 = true := stable.stack_write entry (16 * k) 8 (by omega)
  have right : (pushed s k).mem.canWrite (addr + 8) 8 = true := by
    change (pushed s k).mem.canWrite ((frame s).base + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stable.stack_write entry (16 * k + 8) 8 (by omega)
  have merged := append_word_pair s.mem (frame s).base bytes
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
    rw [save_offset _ _ _ _ _ aligned left right]
    obtain ⟨aValue, bValue⟩ := pair_values s k positive fit
    unfold savePair
    rw [aValue, bValue]
    change ((pushed s k).setMem (((s.mem.writeBytes (frame s).base bytes).write64 addr
      (s.readReg64 (saveOrder k).1)).write64 (addr + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have pc : sitePC s.pc (k + 1) + 4#64 = sitePC s.pc (k + 1 + 1) := by
      unfold sitePC
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    change ((pushed s k).setMem (s.mem.writeBytes (frame s).base (savedBytes s (k + 1)))).setPC
      (sitePC s.pc (k + 1) + 4#64) = _
    rw [pc]
    rfl
  have retired := call_site entry i loaded entry.running rfl executed
  change Replay s.pc (continuation s) (pushed s k) [observe (pushed s k) instructions[k + 1]!] (pushed s (k + 1)) at retired
  rw [pair_decode k positive fit] at retired
  exact retired

def saveTrace (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => saveTrace s n ++ [⟨sitePC s.pc (n + 2), none,
      some ((frame s).base + BitVec.ofNat 64 (16 * (n + 1)), 16)⟩]

theorem saves {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (bound : n ≤ 5) :
    Replay s.pc (continuation s) (pushed s 1) (saveTrace s n) (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (save_next entry (n + 1) (by omega) (by omega))

def setupTrace (s : State) : List Access :=
  [⟨s.pc, none, some ((frame s).base, 16)⟩, ⟨s.pc + 4, none, none⟩] ++ saveTrace s 5

theorem setup {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) s (setupTrace s) (pushed s 6) :=
  (initial_pair entry).append ((assign_fp entry).append (saves entry 5 (by decide)))

theorem stack_word_unchanged {actual : Nat} {s : State} (entry : Entry actual s) (address : Address)
    (away : ∀ i < 8, ¬ (frame s).Contains (address + BitVec.ofNat 64 i)) :
    (pushed s 6).mem.read64 address = s.mem.read64 address := by
  have memory : (pushed s 6).mem = s.mem.writeBytes (frame s).base (savedBytes s 6) := by
    simp only [pushed, frame, Discv5.Bucket.ARM64.stack, State.setMem, State.setPC, State.writeReg64] <;> rfl
  rw [memory, read64_bytes, read64_bytes, readBytes_outside]
  rintro addr ⟨i, byte, rfl⟩ ⟨j, hit, equals⟩
  apply away i byte
  rw [equals]
  exact offset_in (stack_ok entry) (by rwa [saved_length] at hit)

theorem scratch_valid {actual : Nat} {s : State} (entry : Entry actual s) : (scratchLoan s).Valid := by
  change (s.readReg64 .x0 + 16#64).toNat + 8 ≤ 2^64
  have fits := entry.inputAddressValid
  rw [BitVec.toNat_add]
  change ((s.readReg64 .x0).toNat + 16) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem pushed_scratch {actual : Nat} {s : State} (entry : Entry actual s) :
    (pushed s 6).mem.read64 (scratchField s) = buffer s := by
  apply stack_word_unchanged entry
  intro i hi inside
  exact (entry.frameApart _ inside).2.2.1 (offset_in (scratch_valid entry) hi)

theorem pushed_size {actual : Nat} {s : State} (entry : Entry actual s) :
    (pushed s 6).mem.read64 (buffer s) = s.mem.read64 (buffer s) := by
  apply stack_word_unchanged entry
  intro i hi inside
  have valid := borrow_valid entry
  have fit := entry.usedFits
  have field : i < (loan s).size := by
    change i < capacity s
    rw [entry.sizeHeader]
    change 24 + used s ≤ actual at fit
    omega
  exact (entry.frameApart _ inside).2.2.2 (offset_in valid field)

theorem pushed_count {actual : Nat} {s : State} (entry : Entry actual s) :
    (pushed s 6).mem.read64 (countField s) = s.mem.read64 (countField s) := by
  apply stack_word_unchanged entry
  intro i hi inside
  have fit : 16 + 8 ≤ (loan s).size := by
    change 24 ≤ capacity s
    rw [entry.sizeHeader]
    have within := entry.usedFits
    change 24 + used s ≤ actual at within
    omega
  exact (entry.frameApart _ inside).2.2.2 (group_span (borrow_valid entry) (offset := 16) (width := 8) fit i hi)

end Discv5.Action.ARM64
