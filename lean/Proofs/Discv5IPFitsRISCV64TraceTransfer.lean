import Proofs.Discv5IPFitsRISCV64MemorySites

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem completed_trace_property_transfers {p : Placement} {s t u : Machine} {base : Address}
    {trace seen : List Event} (entry : Entry p s base)
    (run : Replay base (returnPC s) s trace t) (returned : t.regs.get? .PC = some (returnPC s))
    (steps : Replay base (returnPC s) s seen u) (property : Event → Prop)
    (safe : ∀ event ∈ trace, property event) : ∀ event ∈ seen, property event := by
  obtain ⟨tail, eq, _⟩ := run.prefix entry returned steps
  intro event belongs
  apply safe event
  rw [eq]
  exact List.mem_append_left _ belongs

theorem completed_trace_take {p : Placement} {s t u : Machine} {base : Address}
    {trace seen : List Event} (entry : Entry p s base)
    (run : Replay base (returnPC s) s trace t) (returned : t.regs.get? .PC = some (returnPC s))
    (steps : Replay base (returnPC s) s seen u) : trace.take seen.length = seen := by
  obtain ⟨tail, eq, _⟩ := run.prefix entry returned steps
  rw [eq]
  simp

theorem partial_trace_equal_of_completed {p q : Placement} {s t sf tf su tu : Machine}
    {baseA baseB : Address} {fullA fullB partialA partialB : List Event}
    (ea : Entry p s baseA) (eb : Entry q t baseB)
    (ra : Replay baseA (returnPC s) s fullA sf) (rb : Replay baseB (returnPC t) t fullB tf)
    (ca : sf.regs.get? .PC = some (returnPC s)) (cb : tf.regs.get? .PC = some (returnPC t))
    (sa : Replay baseA (returnPC s) s partialA su) (sb : Replay baseB (returnPC t) t partialB tu)
    (fullEqual : fullA = fullB) (sameLength : partialA.length = partialB.length) :
    partialA = partialB := by
  have a := completed_trace_take ea ra ca sa
  have b := completed_trace_take eb rb cb sb
  rw [fullEqual, sameLength] at a
  exact a.symm.trans b

theorem completed_entry_prefix {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (run : Replay base (returnPC s) s trace t)
    (returned : t.regs.get? .PC = some (returnPC s)) :
    ∃ tail, trace = ([observed s base (siteAt 0)] ++ spillTrace p s base 13 (by decide)).map Event.caller ++ tail := by
  obtain ⟨tail, eq, _⟩ := run.prefix entry returned (entry_path entry).toReplay
  exact ⟨tail, eq⟩

theorem completed_entry_write_grants {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (run : Replay base (returnPC s) s trace t)
    (returned : t.regs.get? .PC = some (returnPC s)) :
    ∃ tail, trace = ([observed s base (siteAt 0)] ++ spillTrace p s base 13 (by decide)).map Event.caller ++ tail ∧
      ∀ event ∈ ([observed s base (siteAt 0)] ++ spillTrace p s base 13 (by decide)),
        (∀ a w, event.write = some (a, w) → w = 8 ∧ ∀ i < w,
          (stack s).Contains (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i)) ∧ event.read = none := by
  obtain ⟨tail, eq⟩ := completed_entry_prefix entry run returned
  exact ⟨tail, eq, entry_trace_data entry⟩

end Discv5.IPFits.RISCV64
