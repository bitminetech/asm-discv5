import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationReturn
import ImportedProofs.Discv5ENRDecode.ARM64WriteCoverage

namespace Discv5.ENRDecode.ARM64

open Arm64
open Discv5.Bucket.ARM64 (savedBytes saved_length read_from_byte_grants)

theorem savedReturnFrame_afterPrologue {initial s : State} (sp : s.sp = frameBase initial)
    (aligned : initial.sp.toNat % 16 = 0)
    (mem : s.mem = initial.mem.writeBytes (frameBase initial) (savedBytes initial 6))
    (permission : ∀ i < 96, (initial.mem.perm (frameBase initial + BitVec.ofNat 64 i)).r = true) :
    SavedReturnFrame initial s := by
  refine ⟨sp, Discv5.Bucket.ARM64.sp_aligned (sp.symm ▸ frameBase_aligned initial aligned), ?_, ?_⟩
  · intro i bound
    apply read_from_byte_grants
    intro j hj
    rw [mem, sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact writtenByte_readable (by rw [saved_length]; omega) (permission _ (by omega))
  · intro i _
    rw [mem, sp]

theorem SavedReturnFrame.transport {initial s t : State} (saved : SavedReturnFrame initial s)
    (sp : t.sp = s.sp)
    (cells : ∀ i < 96, t.mem.cells (s.sp + BitVec.ofNat 64 i) = s.mem.cells (s.sp + BitVec.ofNat 64 i)) :
    SavedReturnFrame initial t := by
  refine ⟨sp.trans saved.stack, ?_, ?_, ?_⟩
  · simpa only [State.spAligned, sp] using saved.aligned
  · intro i bound
    rw [sp]
    have same : ∀ j < 8, t.mem.cells (s.sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
        s.mem.cells (s.sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact cells _ (by omega)
    exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans (saved.readable i bound)
  · intro i hi
    rw [sp, show t.mem.read8 (s.sp + BitVec.ofNat 64 i) = s.mem.read8 (s.sp + BitVec.ofNat 64 i) by
      simp only [Memory.read8, cells i hi]]
    exact saved.bytes i hi

end Discv5.ENRDecode.ARM64
