import Proofs.Discv5BucketARM64Execute
import Proofs.Discv5BucketARM64Memory

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm writeBytes_append writeBytes_readable)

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

theorem offset_in {region : Region} (valid : region.Valid) {i : Nat} (offset : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  change region.base.toNat ≤ (region.base + BitVec.ofNat 64 i).toNat ∧
    (region.base + BitVec.ofNat 64 i).toNat < region.base.toNat + region.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + i < 2 ^ 64 by omega)]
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
    Discv5.LogDistance.ARM64.ImageLoaded (target s.pc) (s.mem.writeBytes (stack s).base bytes) := by
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.calleeImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry size
    intro stackHit
    apply (entry.stackSeparate _ stackHit).2.1
    have fit : 4 * i.val + j < (calleeCode s).size := by
      change 4 * i.val + j < 64
      have := i.isLt
      omega
    have := offset_in entry.calleeCodeValid fit
    change (calleeCode s).Contains (target s.pc + BitVec.ofNat 64 (4 * i.val + j)) at this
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
    apply (entry.stackSeparate _ stackHit).1
    have fit : 4 * i.val + j < (callerCode s).size := by
      change 4 * i.val + j < 72
      have := i.isLt
      omega
    have := offset_in entry.callerCodeValid fit
    change (callerCode s).Contains (s.pc + BitVec.ofNat 64 (4 * i.val + j)) at this
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

end Discv5.Bucket.ARM64
