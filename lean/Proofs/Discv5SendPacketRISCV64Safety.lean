import Requirements.Discv5SendPacketRISCV64
import Proofs.Discv5SendPacketRISCV64Grants

namespace Discv5.SendPacket.RISCV64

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

private theorem copy_safety {p : Placement} {s c t : Machine} {actual : Nat}
    {base resume : Address} {source output : Region} {events : List Discv5.Copy.RISCV64.Access}
    (copy : CheckedCopy) (entry : Entry p actual s base) (fits : Fits p s)
    (ready : CopyReady p s c base source output resume) (loans : CopyLoans p s base source output resume)
    (ran : Discv5.Copy.RISCV64.Call (copyPC base) c t events) :
    SafeCopy p s base events := by
  obtain ⟨region, input, _⟩ := copy_region_arguments ready loans
  have safe := copy.memorySafety (copyPlacement p) (copyPC base) c t events (copy_entry entry fits ready loans) ran
  refine ⟨?_, ?_, ?_⟩
  · intro e he g hg i hi
    have hit := safe.1 e he g hg
    exact ⟨.inr (.inr (hit.1 i hi)), hit.2 i hi⟩
  · intro a seen
    have hit := safe.2.1 a seen
    rw [input] at hit
    exact ⟨.inl (loans.sourceRead a hit.1), hit.2⟩
  · intro a seen
    have hit := safe.2.2.1 a seen
    rw [region] at hit
    have owns : CanWrite p s a := .inr (action_in_buffer entry fits (.inl (loans.destinationWrite a hit.1)))
    exact ⟨owns, hit.2, entry.platform.normal _ owns⟩

private theorem copy_safety_append {p : Placement} {s : Machine} {base : Address}
    {a b : List Discv5.Copy.RISCV64.Access} (left : SafeCopy p s base a) (right : SafeCopy p s base b) :
    SafeCopy p s base (a ++ b) := by
  refine ⟨fun e h => (List.mem_append.mp h).elim (left.1 e) (right.1 e), ?_, ?_⟩
  · intro addr hit
    rw [List.filterMap_append] at hit
    exact (List.mem_append.mp hit).elim (left.2.1 addr) (right.2.1 addr)
  · intro addr hit
    rw [List.filterMap_append] at hit
    exact (List.mem_append.mp hit).elim (left.2.2 addr) (right.2.2 addr)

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
      rcases seen with ((before | middle) | setup) | after
      · exact entry_grants entry event before
      · have phase := shape.tail
        by_cases fits : Fits p s
        · rw [if_pos fits] at phase
          rw [phase.1] at middle
          exact endpoint_grants entry event middle
        · rw [if_neg fits] at phase
          rw [phase.1] at middle
          simp only [List.mem_singleton] at middle
          subst event
          exact plain_granted entry 24 rfl rfl
      · have phase := shape.tail
        by_cases fits : Fits p s
        · rw [if_pos fits] at phase
          rw [phase.2.1] at setup
          exact packet_grants entry fits event setup
        · rw [if_neg fits] at phase
          rw [phase.2.1] at setup
          cases setup
      · exact return_grants entry event after
    refine ⟨?_, ?_, ?_⟩
    · intro g hg i hi
      have hit := safe.1 g hg i hi
      exact ⟨.inl hit.1, hit.2⟩
    · exact safe.2.1
    · exact safe.2.2
  · intro event seen
    have safe := actionSafety.1 event seen
    refine ⟨?_, ?_, ?_⟩
    · intro g hg i hi
      have hit := safe.2.1 g hg i hi
      exact ⟨.inr (.inl (.inl hit.1)), hit.2⟩
    · intro addr width hit i hi
      have h := safe.2.2.1 addr width hit i hi
      exact ⟨action_reads ready values h.1, h.2⟩
    · intro addr width hit i hi
      have h := safe.2.2.2 addr width hit i hi
      have owns := action_writes ready values h.1
      exact ⟨owns, h.2, entry.platform.normal _ owns⟩
  · intro event seen
    have safe := actionSafety.2.1 event seen
    refine ⟨?_, ?_⟩
    · intro g hg i hi
      have hit := safe.2.1 g hg i hi
      exact ⟨.inr (.inl (.inr hit.1)), hit.2⟩
    · intro addr hit
      have h := safe.2.2 addr hit
      have owns := action_writes ready values (.inr h.1)
      exact ⟨owns, h.2, entry.platform.normal _ owns⟩
  · have phase := shape.tail
    by_cases fits : Fits p s
    · rw [if_pos fits] at phase
      obtain ⟨_, _, c, w, d, x, first, endpointCall, second, packetCall⟩ := phase
      exact copy_safety_append
        (copy_safety copy entry fits first (endpoint_loans entry fits) endpointCall)
        (copy_safety copy entry fits second (data_loans entry fits) packetCall)
    · rw [if_neg fits] at phase
      simp [SafeCopy, Transcript.copy, phase.2.2.1, phase.2.2.2]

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

end Discv5.SendPacket.RISCV64
