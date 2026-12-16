import Proofs.Discv5PacketEncodeARM64Record
import Proofs.Discv5BucketARM64Prologue

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm writeBytes_append)
open Discv5.Bucket.ARM64 (stack saved_length savedBytes saveOrder pushed
  firstPushed sp_aligned savePair append_word_pair write64_bytes wordBytes
  read32_agrees offset_in)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

structure SaveEntry (p : Children) (calls : CallWords) (s : State) : Prop where
  running : s.status = .Running
  relocations : Relocations s.pc p calls
  callerImage : ImageLoaded s.pc calls s.mem
  callerCodeValid : (⟨s.pc,624⟩ : Region).Valid
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  stackSeparate : (stack s).Disjoint ⟨s.pc,624⟩

variable {targets : Children} {calls : CallWords}

theorem Path.append {base : Address} {s m t : State} {head tail : List (State × Instr)}
    (first : Path base calls s head m) (rest : Path base calls m tail t) :
    Path base calls s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | more run fetch _ ih => exact .more run fetch (ih rest)

theorem stack_pointer_nat {s : State} (entry : SaveEntry targets calls s) : (stack s).base.toNat = s.sp.toNat - 96 := by
  change (s.sp - 96#64).toNat = _
  exact BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {s : State} (entry : SaveEntry targets calls s) : (stack s).Valid := by
  change (stack s).base.toNat + 96 ≤ 2 ^ 64
  rw [stack_pointer_nat entry]
  have bound := s.sp.isLt
  omega

theorem stack_aligned {s : State} (entry : SaveEntry targets calls s) : (stack s).base.toNat % 16 = 0 := by
  rw [stack_pointer_nat entry]
  have aligned := entry.stackAligned
  have lower := entry.stackLower
  omega

theorem stack_prefix_outside {s : State} (entry : SaveEntry targets calls s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) {p : Address} (outside : ¬(stack s).Contains p) :
    (s.mem.writeBytes (stack s).base bytes).cells p = s.mem.cells p := by
  apply writeBytes_outside
  rintro ⟨i, hi, rfl⟩
  exact outside (offset_in (stack_valid entry) (by change i < 96; omega))

theorem stack_grant {s : State} (entry : SaveEntry targets calls s) (bytes : List (BitVec 8)) (off w : Nat)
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

theorem caller_image_after_pushes {s : State} (entry : SaveEntry targets calls s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) :
    ImageLoaded s.pc calls (s.mem.writeBytes (stack s).base bytes) := by
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.callerImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry size
    intro stackHit
    apply entry.stackSeparate _ stackHit
    have fit : 4 * i.val + j < 624 := by
      change 4 * i.val + j < 624
      have := i.isLt
      omega
    have := offset_in entry.callerCodeValid fit
    change (⟨s.pc,624⟩ : Region).Contains (s.pc + BitVec.ofNat 64 (4 * i.val + j)) at this
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem retire_at {s current next : State} (entry : SaveEntry targets calls s) (i : Site)
    (loaded : ImageLoaded s.pc calls current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC s.pc i)
    (exec : (program s.pc calls).evalInst (instructions s.pc targets)[i.val]! current = next) :
    Path s.pc calls current [(current,(instructions s.pc targets)[i.val]!)] next :=
  Cursor.more (i := i) ⟨running,pc,loaded⟩ entry.relocations rfl exec (.done _)

set_option maxRecDepth 5000 in
theorem initial_pair {s : State} (entry : SaveEntry targets calls s) :
    Path s.pc calls s [(s,(instructions s.pc targets)[0]!)] (firstPushed s) := by
  have aligns := sp_aligned entry.stackAligned
  have first : s.mem.canWrite (s.sp - 96#64) 8 = true := by
    simpa [stack] using stack_grant entry [] 0 8 (by decide)
  have second : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true :=
    stack_grant entry [] 8 8 (by decide)
  have stepped : (program s.pc calls).evalInst (instructions s.pc targets)[0]! s = firstPushed s := by
    change (program s.pc calls).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
    rw [show (program s.pc calls).evalInst _ s = _ from
      Discv5.Bucket.ARM64.save_first s.pc s aligns first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (stack s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((stack s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (stack s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  exact retire_at entry 0 entry.callerImage entry.running (by simp [sitePC]) stepped

theorem assign_fp {s : State} (entry : SaveEntry targets calls s) :
    Path s.pc calls (firstPushed s) [(firstPushed s,(instructions s.pc targets)[1]!)] (pushed s 1) := by
  have loaded : ImageLoaded s.pc calls (firstPushed s).mem :=
    caller_image_after_pushes entry (by simp [saved_length])
  have step : (program s.pc calls).evalInst (instructions s.pc targets)[1]! (firstPushed s) = pushed s 1 := by
    change (program s.pc calls).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    rw [show (program s.pc calls).evalInst _ (firstPushed s) = _ from
      Discv5.Bucket.ARM64.add_imm s.pc (firstPushed s) (.gpr 29) .sp 0]
    change ((firstPushed s).writeReg64 (.gpr 29) ((stack s).base + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    change _ = _
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact retire_at entry 1 loaded entry.running rfl step

private theorem pair_decode (base : Addr) (k : Nat) (hk : 0 < k) (fit : k < 6) :
    (instructions base targets)[k + 1]! =
      .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k))) := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 6) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
theorem save_next {s : State} (entry : SaveEntry targets calls s) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Path s.pc calls (pushed s k)
      [(pushed s k,(instructions s.pc targets)[k + 1]!)]
      (pushed s (k + 1)) := by
  let i : Site := ⟨k + 1, by omega⟩
  let saved := savedBytes s k
  let a := (stack s).base + BitVec.ofNat 64 (16 * k)
  have load : ImageLoaded s.pc calls (pushed s k).mem :=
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
  have executed : (program s.pc calls).evalInst (instructions s.pc targets)[i.val]! (pushed s k) = pushed s (k + 1) := by
    change (program s.pc calls).evalInst (instructions s.pc targets)[k + 1]! (pushed s k) = _
    rw [pair_decode (targets := targets) s.pc k positive fit, show (program s.pc calls).evalInst _ (pushed s k) = _ from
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
  exact retire_at entry i load entry.running rfl executed

def saveTrace (s : State) (targets : Children) : Nat → List (State × Instr)
  | 0 => []
  | n+1 => saveTrace s targets n ++ [(pushed s (n+1),(instructions s.pc targets)[n+1+1]!)]

def setupTrace (s : State) (targets : Children) : List (State × Instr) :=
  (s,(instructions s.pc targets)[0]!) :: (firstPushed s,(instructions s.pc targets)[1]!) ::
    saveTrace s targets 5

theorem saves {s : State} (entry : SaveEntry targets calls s) (n : Nat) (bound : n ≤ 5) :
    Path s.pc calls (pushed s 1) (saveTrace s targets n) (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (save_next entry (n + 1) (by omega) (by omega))

theorem setup {s : State} (entry : SaveEntry targets calls s) :
    Path s.pc calls s (setupTrace s targets) (pushed s 6) :=
  (initial_pair entry).append ((assign_fp entry).append (saves entry 5 (by decide)))

theorem setup_cursor (s : State) :
    (pushed s 6).pc = sitePC s.pc 7 ∧ (pushed s 6).sp = (stack s).base ∧
    (pushed s 6).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) ∧
    (pushed s 6).status = s.status ∧ (pushed s 6).readReg64 .x0 = s.readReg64 .x0 ∧
    (pushed s 6).readReg64 .x1 = s.readReg64 .x1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
