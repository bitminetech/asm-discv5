import Proofs.Discv5LookupDistancesARM64
import Proofs.Discv5BucketARM64Prologue

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in wordBytes write64_bytes read32_agrees append_word_pair
  savedBytes saved_length saveOrder firstPushed pushed setupTrace saveTrace
  save_first save_offset savePair add_imm sp_aligned)
open Discv5.Zero.ARM64 (allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm writeBytes_append writeBytes_readable)

theorem stack_base {s : State} (entry : Entry s) : (stack s).base.toNat = s.sp.toNat - 96 :=
  BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {s : State} (entry : Entry s) : (stack s).Valid := by
  change (stack s).base.toNat + 96 ≤ 2 ^ 64
  rw [stack_base entry]
  have bound := s.sp.isLt
  omega

theorem stack_aligned {s : State} (entry : Entry s) : (stack s).base.toNat % 16 = 0 := by
  rw [stack_base entry]
  have aligned := entry.stackAligned
  have lower := entry.stackLower
  omega

theorem spill_outside {s : State} (entry : Entry s) {bytes : List (BitVec 8)} (size : bytes.length ≤ 96)
    {p : Address} (outside : ¬(stack s).Contains p) :
    (s.mem.writeBytes (stack s).base bytes).cells p = s.mem.cells p := by
  apply writeBytes_outside
  rintro ⟨i, hi, rfl⟩
  exact outside (offset_in (stack_valid entry) (by change i < 96; omega))

theorem stack_write {s : State} (entry : Entry s) (bytes : List (BitVec 8)) (off width : Nat)
    (fits : off + width ≤ 96) :
    (s.mem.writeBytes (stack s).base bytes).canWrite ((stack s).base + BitVec.ofNat 64 off) width = true := by
  have outer := entry.stackWrite
  unfold Memory.canWrite at outer ⊢
  rw [writeBytes_allPerm]
  have split : 96 = off + (width + (96 - off - width)) := by omega
  rw [split, allPerm_split (p := off)] at outer
  have remaining := (Bool.and_eq_true_iff.mp outer).2
  rw [allPerm_split (p := width)] at remaining
  exact (Bool.and_eq_true_iff.mp remaining).1

private theorem read32_after_spill {s : State} (entry : Entry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) {r : Region} (valid : r.Valid)
    (separate : ∀ p, (stack s).Contains p → ¬ r.Contains p) {off : Nat} (fits : off + 4 ≤ r.size) :
    (s.mem.writeBytes (stack s).base bytes).read32 (r.base + BitVec.ofNat 64 off) =
      s.mem.read32 (r.base + BitVec.ofNat 64 off) := by
  apply read32_agrees
  intro j hj
  apply spill_outside entry size
  intro hit
  apply separate _ hit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem caller_image_spill {s : State} (entry : Entry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) : ImageLoaded s.pc (s.mem.writeBytes (stack s).base bytes) := by
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.callerImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · have offset := read32_after_spill entry size entry.callerCodeValid
      (fun p hit => (entry.stackSeparate p hit).1)
      (off := 4 * i.val) (by change 4 * i.val + 4 ≤ 160; have := i.isLt; omega)
    exact offset.trans encoded

theorem callee_image_spill {s : State} (entry : Entry s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 96) :
    Discv5.LogDistance.ARM64.ImageLoaded (calleeAddress s.pc) (s.mem.writeBytes (stack s).base bytes) := by
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.calleeImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · have offset := read32_after_spill entry size entry.calleeCodeValid
      (fun p hit => (entry.stackSeparate p hit).2.1)
      (off := 4 * i.val) (by change 4 * i.val + 4 ≤ 64; have := i.isLt; omega)
    exact offset.trans encoded

set_option maxRecDepth 5000 in
theorem push_link {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) s [⟨s.pc, none, some ((stack s).base, 16)⟩] (firstPushed s) := by
  have left : s.mem.canWrite (s.sp - 96#64) 8 = true := by
    simpa [Discv5.Bucket.ARM64.stack] using stack_write entry [] 0 8 (by decide)
  have right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true := stack_write entry [] 8 8 (by decide)
  have step : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
    rw [save_first _ _ (sp_aligned entry.stackAligned) left right]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (stack s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((stack s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (stack s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have retired := retire_at entry 0 entry.callerImage entry.running (by simp) step
  change Replay s.pc (continuation s) s [⟨s.pc, none, some (s.sp + (-96#64), 16)⟩] (firstPushed s) at retired
  rw [← BitVec.sub_eq_add_neg] at retired
  exact retired

private theorem frame_pointer_step (s : State) :
    (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = pushed s 1 := by
  rw [add_imm]
  change ((firstPushed s).writeReg64 (.gpr 29) ((stack s).base + 0#64)).advancePC = _
  rw [BitVec.add_zero]
  unfold firstPushed pushed
  simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
  rfl

theorem pushed_mem (s : State) (n : Nat) : (pushed s n).mem = s.mem.writeBytes (stack s).base (savedBytes s n) := by
  simp only [pushed, State.setPC, State.writeReg64, State.setMem]

private theorem first_mem (s : State) : (firstPushed s).mem = s.mem.writeBytes (stack s).base (savedBytes s 1) := by
  simp only [firstPushed, State.advancePC, State.writeReg64, State.setMem]

private theorem fetch_spill {s : State} (entry : Entry s) (bytes : List (BitVec 8)) (fit : bytes.length ≤ 96)
    (index : Fin 40) :
    (Discv5.Bucket.ARM64.program s.pc).fetchMem (s.mem.writeBytes (stack s).base bytes)
      (s.pc + BitVec.ofNat 64 (4 * index.val)) = some instructions[index.val]! := by
  rw [same_fetch]
  exact image_fetch (caller_image_spill entry fit) index

private theorem frame_pointer_fetch {s : State} (entry : Entry s) :
    (Discv5.Bucket.ARM64.program s.pc).fetchMem (firstPushed s).mem (firstPushed s).pc =
      some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := by
  have fits : (savedBytes s 1).length ≤ 96 := by rw [saved_length]; decide
  rw [first_mem]
  exact fetch_spill entry (savedBytes s 1) fits ⟨1, by decide⟩

private theorem caller_site_distinct {s : State} (entry : Entry s) {d : Nat} (offset : d < 160) :
    s.pc + BitVec.ofNat 64 d ≠ continuation s := by
  intro equal
  have region : (callerCode s).Contains (s.pc + BitVec.ofNat 64 d) := offset_in entry.callerCodeValid offset
  exact entry.continuationSeparate.1 (equal ▸ region)

private theorem plain_retire {base stop : Address} {u v : State} {inst : Instr}
    (running : u.status = .Running) (inside : u.pc ≠ stop)
    (fetched : (Discv5.Bucket.ARM64.program base).fetchMem u.mem u.pc = some inst)
    (stepped : (Discv5.Bucket.ARM64.program base).evalInst inst u = v) :
    Replay base stop u [observe u inst] v := by
  rw [← stepped]
  exact .next running inside fetched (.done _)

theorem set_frame_pointer {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) (firstPushed s) [⟨s.pc + 4, none, none⟩] (pushed s 1) :=
  plain_retire (base := s.pc) (stop := continuation s) (u := firstPushed s) (v := pushed s 1)
    entry.running (caller_site_distinct entry (d := 4) (by decide)) (frame_pointer_fetch entry) (frame_pointer_step s)

private theorem saved_pair (k : Nat) (positive : 0 < k) (fit : k < 6) :
    instructions[k + 1]! =
      .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k))) := by
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pair_inputs (s : State) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
private theorem push_pair {s : State} (entry : Entry s) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Replay s.pc (continuation s) (pushed s k)
      [⟨s.pc + BitVec.ofNat 64 (4 * (k + 1)), none, some ((stack s).base + BitVec.ofNat 64 (16 * k), 16)⟩]
      (pushed s (k + 1)) := by
  let i : Fin 40 := ⟨k + 1, by omega⟩
  let saved := savedBytes s k
  let a := (stack s).base + BitVec.ofNat 64 (16 * k)
  have loaded : ImageLoaded s.pc (pushed s k).mem :=
    caller_image_spill entry (bytes := saved) (by dsimp [saved]; rw [saved_length]; omega)
  have aligned : (pushed s k).spAligned = true := sp_aligned (stack_aligned entry)
  have left : (pushed s k).mem.canWrite a 8 = true := stack_write entry saved (16 * k) 8 (by omega)
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite ((stack s).base + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_write entry saved (16 * k + 8) 8 (by omega)
  have bytes := append_word_pair s.mem (stack s).base saved
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change (((s.mem.writeBytes (stack s).base saved).write64
      ((stack s).base + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      ((stack s).base + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2)) =
    s.mem.writeBytes (stack s).base (savedBytes s (k + 1)) at bytes
  rw [saved_length] at bytes
  have stepped : (program s.pc).evalInst instructions[i.val]! (pushed s k) = pushed s (k + 1) := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst instructions[k + 1]! (pushed s k) = _
    rw [saved_pair k positive fit, save_offset _ _ _ _ _ aligned left right]
    obtain ⟨first, second⟩ := pair_inputs s k positive fit
    unfold savePair
    rw [first, second]
    change ((pushed s k).setMem (((s.mem.writeBytes (stack s).base saved).write64 a
      (s.readReg64 (saveOrder k).1)).write64 (a + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [bytes]
    have pc : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 = s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4 * (k + 1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [pushed, State.setMem, State.setPC, State.advancePC, pc]
    rfl
  have retired := retire_at entry i loaded entry.running rfl stepped
  change Replay s.pc (continuation s) (pushed s k) [observe (pushed s k) instructions[k + 1]!] (pushed s (k + 1)) at retired
  rw [saved_pair k positive fit] at retired
  exact retired

private theorem push_remaining {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5) :
    Replay s.pc (continuation s) (pushed s 1) (saveTrace s n) (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _
  | succ n prev => exact (prev (by omega)).append (push_pair entry (n + 1) (by omega) (by omega))

theorem setup {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) s (setupTrace s) (pushed s 6) :=
  (push_link entry).append ((set_frame_pointer entry).append (push_remaining entry 5 (by decide)))

def entered (s : State) : State :=
  ((pushed s 6).writeReg64 .lr (resume s.pc)).setPC (calleeAddress s.pc)

private theorem call_step (s : State) :
    (Discv5.Bucket.ARM64.program s.pc).evalInst (.bl (-11964)) (pushed s 6) = entered s := by
  have link : s.pc + 28 + 4 = resume s.pc := by rw [BitVec.add_assoc]; rfl
  change ((pushed s 6).writeReg64 .lr (s.pc + 28 + 4)).setPC (s.pc + 28 + (-11964#64)) = _
  rw [call_target, link]
  rfl

private theorem call_fetch {s : State} (entry : Entry s) :
    (Discv5.Bucket.ARM64.program s.pc).fetchMem (pushed s 6).mem (pushed s 6).pc = some (.bl (-11964)) := by
  have fits : (savedBytes s 6).length ≤ 96 := by rw [saved_length]; decide
  rw [pushed_mem]
  exact fetch_spill entry (savedBytes s 6) fits ⟨7, by decide⟩

set_option maxRecDepth 5000 in
theorem invoke {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) (pushed s 6) [⟨s.pc + 28, none, none⟩] (entered s) :=
  plain_retire (base := s.pc) (stop := continuation s) (u := pushed s 6) (v := entered s) (inst := .bl (-11964))
    entry.running (caller_site_distinct entry (d := 28) (by decide)) (call_fetch entry) (call_step s)

end Discv5.LookupDistances.ARM64
