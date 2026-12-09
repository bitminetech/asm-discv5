import Proofs.Discv5EmitFoundRISCV64Trace

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option Elab.async false
set_option maxRecDepth 7000

theorem copy_grants {p : Placement} {s u v : Machine} {actual : Nat} {base resume : Address}
    {source output : Region} {events : List Discv5.Copy.RISCV64.Access}
    (copy : CheckedCopy) (entry : Entry p actual s base) (fits : Fits p s)
    (ready : CopyReady p s u base source output resume) (loans : CopyLoans p s base source output resume)
    (called : Discv5.Copy.RISCV64.Call (copyPC base) u v events) : SafeCopy p s base events := by
  obtain ⟨region, input, _⟩ := copy_region_arguments ready loans
  have safe := copy.memorySafety (copyPlacement p) (copyPC base) u v events (copy_entry entry fits ready loans) called
  refine ⟨?_, ?_, ?_⟩
  · intro e he g hg i hi
    have hit := safe.1 e he g hg
    exact ⟨.inr (.inr (hit.1 i hi)), hit.2 i hi⟩
  · intro a seen
    have source := safe.2.1 a seen
    rw [input] at source
    exact ⟨.inl (loans.sourceRead a source.1), source.2⟩
  · intro a seen
    have dest := safe.2.2.1 a seen
    rw [region] at dest
    have owns : CanWrite p s a := .inr (action_in_buffer entry fits (.inl (loans.destinationWrite a dest.1)))
    exact ⟨owns, dest.2, entry.platform.normal _ owns⟩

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
      rcases seen with ((before | identifier) | record) | after
      · exact entry_grants entry event before
      · have phase := shape.tail
        by_cases fits : Fits p s
        · rw [if_pos fits] at phase
          exact identifier_grants entry fits event (phase.1 ▸ identifier)
        · rw [if_neg fits] at phase
          rw [phase.1, List.mem_singleton] at identifier
          subst event
          exact plain_granted entry 23 rfl rfl
      · have phase := shape.tail
        by_cases fits : Fits p s
        · rw [if_pos fits] at phase
          exact record_grants entry event (phase.2.1 ▸ record)
        · rw [if_neg fits] at phase
          rw [phase.2.1] at record
          cases record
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
      obtain ⟨_, _, ⟨b, c, idReady, idCalled⟩, ⟨d, e, dataReady, dataCalled⟩⟩ := phase
      have idSafe := copy_grants copy entry fits idReady (id_loans entry fits) idCalled
      have dataSafe := copy_grants copy entry fits dataReady (data_loans entry fits) dataCalled
      refine ⟨?_, ?_, ?_⟩
      · intro event seen
        simp only [Transcript.copy, List.mem_append] at seen
        exact seen.elim (idSafe.1 event) (dataSafe.1 event)
      · intro addr seen
        simp only [Transcript.copy, List.filterMap_append, List.mem_append] at seen
        exact seen.elim (idSafe.2.1 addr) (dataSafe.2.1 addr)
      · intro addr seen
        simp only [Transcript.copy, List.filterMap_append, List.mem_append] at seen
        exact seen.elim (idSafe.2.2 addr) (dataSafe.2.2 addr)
    · rw [if_neg fits] at phase
      simp only [SafeCopy, Transcript.copy, phase.2.2.1, phase.2.2.2, List.nil_append,
        List.filterMap_nil, List.not_mem_nil, false_implies, implies_true, and_self]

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

end Discv5.EmitFound.RISCV64
