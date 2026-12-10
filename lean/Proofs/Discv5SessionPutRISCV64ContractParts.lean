import Proofs.Discv5SessionPutRISCV64Peer
import Requirements.Discv5SessionPutRISCV64

namespace Discv5.SessionPut.RISCV64

open Discv5.Baseline

theorem reference_clause : requirements.reference := by
  intro p s t base trace entry complete
  have result := functional entry complete.1 complete.2
  exact ⟨result.pointer, result.payload, result.unchanged⟩

theorem abi_clause : requirements.abi := by
  intro p s t base trace entry complete
  have result := functional entry complete.1 complete.2
  exact ⟨result.pc, result.stack, result.saved, result.frame.1.1⟩

theorem memory_clause : requirements.memorySafety := by
  intro p s t base trace entry complete
  exact ⟨(prefix_observations entry complete.1).2,
    (functional entry complete.1 complete.2).frame.2,
    fun _ _ run => (prefix_observations entry run).2⟩

theorem termination_clause : requirements.termination := by
  intro p s base entry
  obtain ⟨t, trace, run, count, _, _, result⟩ := execution entry
  exact ⟨t, trace, ⟨run, result.pc⟩, count,
    fun _ _ other => ⟨(other.1.unique run other.2 result.pc).2, (other.1.unique run other.2 result.pc).1⟩,
    fun _ _ prefixRun => run.prefix result.pc prefixRun⟩

theorem concurrency_grants : ∀ p s t base trace phys, Entry p s base → Completed base s t trace →
    Peer p s base phys → ∀ e ∈ trace,
    (∀ f ∈ e.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ phys) ∧
    (∀ a w, e.read = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys) ∧
    (∀ a w, e.write = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys) :=
  fun _ _ _ _ _ _ entry run peer e listed => peer_avoids peer ((prefix_observations entry run.1).2 e listed)

theorem concurrency_clause : requirements.concurrency := by
  refine ⟨concurrency_grants, ?_⟩
  intro p s t u base trace head phys value entry completed peer prefixRun
  obtain ⟨terminal, events, segment, _, _, _, result⟩ := execution_segment entry
  obtain ⟨rfl, rfl⟩ := completed.1.unique segment.raw completed.2 result.pc
  obtain ⟨tail, split, _⟩ := completed.1.prefix completed.2 prefixRun
  have remaining : trace.drop head.length = tail := by
    rw [split]
    exact List.drop_left
  rw [remaining]
  exact segment.suffix split prefixRun phys value peer

theorem public_clause : requirements.publicTrace := by
  intro p q s u t v base x y left right shared sx uy
  exact ⟨(public_completion left right shared sx uy).1, (public_completion left right shared sx uy).2.1⟩

theorem disclosure_clause : requirements.disclosure := by
  intro p q s u t v base x y left right shared sx uy
  exact (public_completion left right shared sx uy).2.2

theorem timing_clause : requirements.timing := by
  intro latency p q s u t v base x y left right shared sx uy
  exact public_timing left right shared sx uy latency

theorem effects_clause : requirements.effects := by
  refine ⟨List.all_eq_true.mp (by decide +kernel), ?_⟩
  intro p s t base trace entry complete
  have kept := (functional entry complete.1 complete.2).frame.1.1
  exact ⟨kept.tags, kept.effects, kept.nondeterminism, kept.cycles⟩

end Discv5.SessionPut.RISCV64
