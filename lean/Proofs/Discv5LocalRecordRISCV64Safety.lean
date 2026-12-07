import Proofs.Discv5LocalRecordRISCV64Grants

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option Elab.async false
set_option maxRecDepth 7000

theorem granted_trace {p : Placement} {s : Machine} {base : Address} {trace : Transcript}
    (copy : CheckedCopy) (entry : Entry p s base) (shape : TraceShape p s base trace) :
    TraceGrants p s base trace := by
  have lifted (e : Access) (safe : Granted p s base e) :
      Fetches p base e.granules ∧ (∀ a n, e.read = some (a,n) → ∀ i < n, Reads p s (a + BitVec.ofNat 64 i)) ∧
        (∀ a n, e.write = some (a,n) → ∀ i < n, Writes p s (a + BitVec.ofNat 64 i)) :=
    ⟨fun g hg i hi => ⟨.inl (safe.1 g hg i hi).1, (safe.1 g hg i hi).2⟩, safe.2.1, safe.2.2⟩
  by_cases fits : Fits p s
  · rw [TraceShape, if_pos fits] at shape
    obtain ⟨before, after, ready, t, called⟩ := shape
    refine ⟨?_, ?_⟩
    · intro e seen
      simp only [Transcript.body, before, after, List.mem_append] at seen
      apply lifted
      rcases seen with (head | invoke) | tail
      · exact capacity_grants entry e head
      · exact invoke_grants entry fits e invoke
      · exact success_grants entry e tail
    · obtain ⟨region, input, _⟩ := copy_region_arguments ready
      have safe := copy.memorySafety (copyPlacement p) (copyPC base) _ t trace.copy (copy_entry entry fits ready) called
      refine ⟨?_, ?_, ?_⟩
      · intro e he g hg i hi
        have hit := safe.1 e he g hg
        exact ⟨.inr (hit.1 i hi), hit.2 i hi⟩
      · intro a seen
        have source := safe.2.1 a seen
        rw [input] at source
        exact ⟨.inl (.inr (.inr source.1)), source.2⟩
      · intro a seen
        have dest := safe.2.2.1 a seen
        rw [region] at dest
        have owns : CanWrite p s a := .inr (payload_subset entry fits dest.1)
        exact ⟨owns, dest.2, entry.platform.normal _ owns⟩
  · rw [TraceShape, if_neg fits] at shape
    obtain ⟨before, copied, after⟩ := shape
    refine ⟨?_, ?_⟩
    · intro e seen
      simp only [Transcript.body, before, after, List.append_nil, List.mem_append] at seen
      rcases seen with head | tail
      · exact lifted _ (capacity_grants entry e head)
      · exact lifted _ (return_grants entry e tail)
    · simp only [SafeCopy, copied, List.filterMap_nil, List.not_mem_nil, false_implies, implies_true, and_self]

private theorem word_event_protected {p : Placement} {s : Machine} {base addr : Address} {events : List Access}
    (safe : SafeWordEvents p s base events) (touch : ∃ e ∈ events, WordFootprint addr e) : Protected p s base addr := by
  obtain ⟨e, he, (⟨g, hg, i, hi, rfl⟩ | ⟨start, n, edge, i, hi, rfl⟩)⟩ := touch
  · exact .inl ((safe e he).1 g hg i hi).1
  · rcases edge with read | write
    · exact .inr ((safe e he).2.1 start n read i hi).1
    · exact .inr (.inr ((safe e he).2.2 start n write i hi).1)

theorem footprint_protected {p : Placement} {s : Machine} {base : Address} {trace : Transcript} {addr : Address}
    (safe : TraceGrants p s base trace) (owns : Footprint trace addr) : Protected p s base addr := by
  rcases owns with body | copy
  · exact word_event_protected safe.1 body
  · obtain ⟨e, he, (⟨g, hg, i, hi, rfl⟩ | read | write)⟩ := copy
    · exact .inl (safe.2.1 e he g hg i hi).1
    · exact .inr (safe.2.2.1 addr (List.mem_filterMap.mpr ⟨e, he, read⟩)).1
    · exact .inr (.inr (safe.2.2.2 addr (List.mem_filterMap.mpr ⟨e, he, write⟩)).1)

end Discv5.LocalRecord.RISCV64
