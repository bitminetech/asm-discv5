import Proofs.Discv5CandidateInsertRISCV64Execute
import Proofs.Discv5CandidateFindRISCV64Deterministic

namespace Discv5.CandidateInsert.RISCV64

open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Site)

/-- Instruction offsets identify a single candidate-insert instruction. -/
theorem sites_offsets_nodup : (sites.map (·.offset)).Nodup := by
  decide +kernel

/-- Equal instruction addresses identify the same instruction in the loaded
candidate-insert image. This is a prerequisite for replay determinism. -/
theorem site_at_same_address (base : Address) (i j : SiteIndex)
    (same : sitePC base i = sitePC base j) : siteAt i = siteAt j := by
  apply Discv5.CandidateFind.RISCV64.same_site sites_offsets_nodup (listed i) (listed j)
  apply Discv5.CandidateFind.RISCV64.same_offset
  · have bounds := (site_fits i).2.1
    have imageSmall : image.length < 2^64 := by decide +kernel
    omega
  · have bounds := (site_fits j).2.1
    have imageSmall : image.length < 2^64 := by decide +kernel
    omega
  · exact same

/-- The caller's instruction sites cannot be confused with a nested callee's
entry address, even when addresses are considered modulo 2^64. -/
theorem site_ne_child (base : Address) (i : SiteIndex) (callee : Callee) :
    sitePC base i ≠ childPC base callee := by
  intro same
  have offsets : BitVec.ofNat 64 (siteAt i).offset = callee.targetDelta :=
    (BitVec.add_right_inj base).mp same
  cases callee <;> exact ((by decide +kernel : ∀ j : SiteIndex,
    BitVec.ofNat 64 (siteAt j).offset ≠ _ ) i) offsets

/-- The four linked callee entry points are pairwise distinct. -/
theorem child_pc_injective (base : Address) {a b : Callee}
    (same : childPC base a = childPC base b) : a = b := by
  have offsets : a.targetDelta = b.targetDelta := (BitVec.add_right_inj base).mp same
  cases a <;> cases b <;> simp_all [Callee.targetDelta]

end Discv5.CandidateInsert.RISCV64
