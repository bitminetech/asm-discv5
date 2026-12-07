import Requirements.Discv5CandidateInsertARM64
import Proofs.Discv5CandidateInsertARM64Fetch
import Proofs.Discv5BucketARM64Saved

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_outside writeBytes_readable canRead_split)
open Discv5.Zero.ARM64 (allPerm_split)

theorem stack_base_nat {s : State} (entry : Entry s) : (stack s).base.toNat = s.sp.toNat - 192 :=
  BitVec.toNat_sub_of_le entry.stackLower

theorem frame_base_nat {s : State} (entry : Entry s) : (frame s).base.toNat = s.sp.toNat - 96 := by
  change (s.sp - 96#64).toNat = s.sp.toNat - 96
  apply BitVec.toNat_sub_of_le
  change 96 ≤ s.sp.toNat
  have := entry.stackLower
  omega

theorem frame_offset (s : State) : (frame s).base = (stack s).base + 96#64 := by
  simp only [frame, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem stack_valid {s : State} (entry : Entry s) : (stack s).Valid := by
  change (stack s).base.toNat + 192 ≤ 2^64
  rw [stack_base_nat entry]
  have := s.sp.isLt
  omega

theorem frame_valid {s : State} (entry : Entry s) : (frame s).Valid := by
  change (frame s).base.toNat + 96 ≤ 2^64
  rw [frame_base_nat entry]
  have := s.sp.isLt
  omega

theorem frame_within_stack {s : State} (entry : Entry s) {p : Address} (h : (frame s).Contains p) :
    (stack s).Contains p := by
  change (frame s).base.toNat ≤ p.toNat ∧ p.toNat < (frame s).base.toNat + 96 at h
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 192
  rw [frame_base_nat entry] at h
  rw [stack_base_nat entry]
  have := entry.stackLower
  omega

theorem perm_subspan {m : Memory} {test : Option Perm → Bool} {a : Address} {n : Nat}
    (whole : m.allPerm test a n = true) {offset width : Nat} (fits : offset + width ≤ n) :
    m.allPerm test (a + BitVec.ofNat 64 offset) width = true := by
  have split : n = offset + (width + (n - offset - width)) := by omega
  rw [split, allPerm_split (p := offset)] at whole
  have remaining := (Bool.and_eq_true_iff.mp whole).2
  rw [allPerm_split (p := width)] at remaining
  exact (Bool.and_eq_true_iff.mp remaining).1

theorem read_subspan {m : Memory} {a : Address} {n : Nat}
    (whole : m.canRead a n = true) {offset width : Nat} (fits : offset + width ≤ n) :
    m.canRead (a + BitVec.ofNat 64 offset) width = true := by
  have split : n = offset + (width + (n - offset - width)) := by omega
  rw [split, canRead_split (p := offset)] at whole
  have remaining := (Bool.and_eq_true_iff.mp whole).2
  rw [canRead_split (p := width)] at remaining
  exact (Bool.and_eq_true_iff.mp remaining).1

theorem frame_write {s : State} (entry : Entry s) (saved : List (BitVec 8)) {offset width : Nat}
    (fits : offset + width ≤ 96) :
    (s.mem.writeBytes (frame s).base saved).canWrite ((frame s).base + BitVec.ofNat 64 offset) width = true := by
  have grant := entry.stackWrite
  unfold Memory.canWrite at grant ⊢
  rw [writeBytes_allPerm, frame_offset, BitVec.add_assoc]
  change s.mem.allPerm _ ((stack s).base + (BitVec.ofNat 64 96 + BitVec.ofNat 64 offset)) width = true
  rw [← BitVec.ofNat_add]
  exact perm_subspan grant (by omega)

theorem spills_outside_frame {s : State} (entry : Entry s) {saved : List (BitVec 8)}
    (size : saved.length ≤ 96) {p : Address} (outside : ¬(frame s).Contains p) :
    (s.mem.writeBytes (frame s).base saved).cells p = s.mem.cells p := by
  apply writeBytes_outside
  rintro ⟨i, inside, rfl⟩
  exact outside (offset_in (frame_valid entry) (by change i < 96; omega))

theorem frame_write_outside {s : State} (entry : Entry s) {saved : List (BitVec 8)}
    (size : saved.length ≤ 96) {p : Address} (outside : ¬(stack s).Contains p) :
    (s.mem.writeBytes (frame s).base saved).cells p = s.mem.cells p :=
  spills_outside_frame entry size (fun hit => outside (frame_within_stack entry hit))

theorem read_after_spills {s : State} (entry : Entry s) {saved : List (BitVec 8)}
    (size : saved.length ≤ 96) {region : Region} (valid : region.Valid) (away : region.Disjoint (stack s))
    (readable : s.mem.canRead region.base region.size = true) :
    (s.mem.writeBytes (frame s).base saved).canRead region.base region.size = true := by
  rw [writeBytes_readable]
  · exact readable
  · intro a source dest
    obtain ⟨i, hi, rfl⟩ := source
    obtain ⟨j, hj, atFrame⟩ := dest
    have stackHit := frame_within_stack entry
      (offset_in (frame_valid entry) (show j < 96 by omega))
    exact away _ (offset_in valid hi) (atFrame.symm ▸ stackHit)

theorem code_after_spills {s : State} (entry : Entry s) {saved : List (BitVec 8)}
    (size : saved.length ≤ 96) {region : Region} (linked : region ∈ code s.pc)
    {i : Nat} (width : 4 * i + 4 ≤ region.size) :
    (s.mem.writeBytes (frame s).base saved).read32 (region.base + BitVec.ofNat 64 (4 * i)) =
      s.mem.read32 (region.base + BitVec.ofNat 64 (4 * i)) := by
  apply read32_agrees
  intro j hj
  apply frame_write_outside entry size
  apply (entry.writableSeparate _ (List.mem_append_left _ linked)).1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (entry.codeValid _ linked) (by omega)

theorem caller_image_after_spills {s : State} (entry : Entry s) {saved : List (BitVec 8)}
    (size : saved.length ≤ 96) : ImageLoaded s.pc (s.mem.writeBytes (frame s).base saved) := by
  intro i
  obtain ⟨aligned, executable, encoded⟩ := entry.callerImage i
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply frame_write_outside entry size
    apply (entry.writableSeparate _ (List.mem_append_left _ (caller_in_code s.pc))).1
    have fit : 4 * i.val + j < (callerCode s.pc).size := by
      change 4 * i.val + j < 292
      have := i.isLt
      omega
    have inside := offset_in (caller_valid entry) fit
    change (callerCode s.pc).Contains (s.pc + BitVec.ofNat 64 (4 * i.val + j)) at inside
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at inside

end Discv5.CandidateInsert.ARM64
