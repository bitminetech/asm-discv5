import Requirements.Discv5EmitRecordRISCV64
import Proofs.Discv5EmitRecordRISCV64Grants

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option Elab.async false
set_option maxRecDepth 7000

theorem execution_facts {p : Placement} {s t : Machine} {actual : Nat} {base : Address} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (done : Completed base s t trace) :
    Execution p s t base ∧ TraceShape p s base trace := by
  obtain ⟨_, _, canonical, _, state, shape⟩ := run action copy entry
  obtain ⟨rfl, rfl⟩ := done.unique action entry canonical
  exact ⟨state, shape⟩

theorem granted_trace {p : Placement} {s : Machine} {actual : Nat} {base : Address} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (shape : TraceShape p s base trace) :
    TraceGrants p s base trace := by
  obtain ⟨v, called⟩ := shape.action
  let a := actionStart p s base
  have ready := (prepare_action entry).2
  have values := action_memory_values entry
  have actionSafety := action.memorySafety p actual a (actionPC base) v trace.action (action_entry entry) called
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro event seen
    simp only [Transcript.body, shape.start, shape.finish, List.mem_append] at seen
    have safe : Granted p s base event := by
      rcases seen with (before | middle) | after
      · exact entry_grants entry event before
      · have phase := shape.tail
        by_cases fits : Fits p s
        · rw [if_pos fits] at phase
          exact payload_grants entry fits event (phase.1 ▸ middle)
        · rw [if_neg fits] at phase
          rw [phase.1, List.mem_singleton] at middle
          subst event
          exact plain_granted entry 21 rfl rfl
      · exact return_grants entry event after
    exact ⟨fun g hg i hi => ⟨.inl (safe.1 g hg i hi).1, (safe.1 g hg i hi).2⟩, safe.2.1, safe.2.2⟩
  · intro event seen
    obtain ⟨_, fetch, reads, writes⟩ := actionSafety.1 event seen
    refine ⟨fun g hg i hi => ⟨.inr (.inl (.inl (fetch g hg i hi).1)), (fetch g hg i hi).2⟩, ?_, ?_⟩
    · intro address n hit i hi
      have own := action_reads ready values (reads address n hit i hi).1
      exact ⟨own, entry.platform.readable _ own⟩
    · intro address n hit i hi
      have own := action_writes ready values (writes address n hit i hi).1
      exact ⟨own, entry.platform.writable _ own, entry.platform.normal _ own⟩
  · intro event seen
    obtain ⟨_, fetch, writes⟩ := actionSafety.2.1 event seen
    refine ⟨fun g hg i hi => ⟨.inr (.inl (.inr (fetch g hg i hi).1)), (fetch g hg i hi).2⟩, ?_⟩
    intro address hit
    have own := action_writes ready values (.inr (writes address hit).1)
    exact ⟨own, entry.platform.writable _ own, entry.platform.normal _ own⟩
  · have phase := shape.tail
    by_cases fits : Fits p s
    · rw [if_pos fits] at phase
      obtain ⟨_, t, u, readyCopy, copied⟩ := phase
      obtain ⟨region, input, _⟩ := copy_region_arguments readyCopy
      have safe := copy.memorySafety (copyPlacement p) (copyPC base) _ u trace.copy (copy_entry entry fits readyCopy) copied
      refine ⟨?_, ?_, ?_⟩
      · intro e he g hg i hi
        have hit := safe.1 e he g hg
        exact ⟨.inr (.inr (hit.1 i hi)), hit.2 i hi⟩
      · intro a seen
        have source := safe.2.1 a seen
        rw [input] at source
        exact ⟨.inl (.inr (.inr (.inr source.1))), source.2⟩
      · intro a seen
        have dest := safe.2.2.1 a seen
        rw [region] at dest
        have owns : CanWrite p s a := .inr (action_in_buffer entry fits (.inl (payload_subset entry fits dest.1)))
        exact ⟨owns, dest.2, entry.platform.normal _ owns⟩
    · rw [if_neg fits] at phase
      simp only [SafeCopy, phase.2, List.filterMap_nil, List.not_mem_nil, false_implies, implies_true, and_self]

theorem unchanged_outside {p : Placement} {s t : Machine} (result : Result p s t) : Unwritten p s t := by
  intro a stack output
  have result := result.1
  split at result
  · exact result.2 a stack output
  · exact result a stack

private theorem word_event_protected {p : Placement} {s : Machine} {base addr : Address} {events : List Access}
    (safe : SafeWordEvents p s base events) (touch : ∃ e ∈ events, WordFootprint addr e) : Protected p s base addr := by
  obtain ⟨e, he, (⟨g, hg, i, hi, rfl⟩ | ⟨start, n, edge, i, hi, rfl⟩)⟩ := touch
  · exact .inl ((safe e he).1 g hg i hi).1
  · rcases edge with read | write
    · exact .inr ((safe e he).2.1 start n read i hi).1
    · exact .inr (.inr ((safe e he).2.2 start n write i hi).1)

theorem footprint_protected {p : Placement} {s : Machine} {base : Address} {trace : Transcript} {addr : Address}
    (safe : TraceGrants p s base trace) (owns : Footprint trace addr) : Protected p s base addr := by
  rcases owns with body | action | zero | copy
  · exact word_event_protected safe.1 body
  · exact word_event_protected safe.2.1 action
  · obtain ⟨e, he, (⟨g, hg, i, hi, rfl⟩ | write)⟩ := zero
    · exact .inl ((safe.2.2.1 e he).1 g hg i hi).1
    · exact .inr (.inr ((safe.2.2.1 e he).2 _ write).1)
  · obtain ⟨e, he, (⟨g, hg, i, hi, rfl⟩ | read | write)⟩ := copy
    · exact .inl (safe.2.2.2.1 e he g hg i hi).1
    · exact .inr (safe.2.2.2.2.1 addr (List.mem_filterMap.mpr ⟨e, he, read⟩)).1
    · exact .inr (.inr (safe.2.2.2.2.2 addr (List.mem_filterMap.mpr ⟨e, he, write⟩)).1)

end Discv5.EmitRecord.RISCV64
