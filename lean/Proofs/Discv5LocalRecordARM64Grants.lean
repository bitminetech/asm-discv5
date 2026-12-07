import Proofs.Discv5LocalRecordARM64Public
import Proofs.Discv5CopyARM64Trace
import Proofs.Discv5ENREndpointARM64Steps
import Proofs.Discv5ZeroARM64Trace

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access setupTrace saveTrace slot offset_in)
open Discv5.Action.ARM64 (group_span slice_write)
open Discv5.Copy.ARM64 (canRead_split)
open Discv5.ENREndpoint.ARM64 (within_region)
open Discv5.Zero.ARM64 (allPerm_byte)

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 950000

private theorem read_slice (m : Memory) (p : Address) (n off width : Nat)
    (grant : m.canRead p n = true) (fit : off + width ≤ n) :
    m.canRead (p + BitVec.ofNat 64 off) width = true := by
  have split : n = off + (width + (n - off - width)) := by omega
  rw [split, canRead_split (p := off)] at grant
  have rest := (Bool.and_eq_true_iff.mp grant).2
  rw [canRead_split (p := width)] at rest
  exact (Bool.and_eq_true_iff.mp rest).1

private theorem site_grant {s : State} (entry : Entry s) (i : Site) (read write : Option (Address × Nat))
    (reads : ∀ a w, read = some (a,w) →
      (Span (stack s) a w ∨ Span (lengthLoan s) a w ∨ Span (sizeLoan s) a w) ∧ s.mem.canRead a w = true)
    (writes : ∀ a w, write = some (a,w) →
      (Span (stack s) a w ∨ Span (outputHeader s) a w) ∧ s.mem.canWrite a w = true) :
    BodyGranted s (event s.pc i read write) :=
  ⟨(entry.callerLoaded i).2.1, group_span entry.callerValid (offset := 4 * i.val) (width := 4)
    (by change 4 * i.val + 4 ≤ 124; have := i.isLt; omega), reads, writes⟩

private theorem plain {s : State} (entry : Entry s) (i : Site) : BodyGranted s (event s.pc i) :=
  site_grant entry i none none (by simp) (by simp)

private theorem push_grant {s : State} (entry : Entry s) (i : Site) (off : Nat) (fit : off + 16 ≤ 96) :
    BodyGranted s (event s.pc i none (some ((stack s).base + BitVec.ofNat 64 off, 16))) := by
  apply site_grant entry i _ _ (by simp)
  intro a width obs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj obs)
  exact ⟨.inl (group_span (stack_valid entry) (offset := off) (width := 16) fit),
    slice_write s.mem _ _ _ _ entry.stackWrite fit⟩

private theorem pop_grant {s : State} (entry : Entry s) (i : Site) (off : Nat) (fit : off + 16 ≤ 96) :
    BodyGranted s (event s.pc i (some ((stack s).base + BitVec.ofNat 64 off, 16))) := by
  apply site_grant entry i _ _ _ (by simp)
  intro a width obs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj obs)
  exact ⟨.inl (group_span (stack_valid entry) (offset := off) (width := 16) fit),
    read_slice s.mem _ _ _ _ entry.stackRead fit⟩

private theorem save_granted {s : State} (entry : Entry s) (n : Nat) (fit : n ≤ 5) {e : Access}
    (seen : e ∈ saveTrace s n) : BodyGranted s e := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [saveTrace, List.mem_append, List.mem_singleton] at seen
    rcases seen with earlier | rfl
    · exact ih (by omega) earlier
    · exact push_grant entry ⟨n + 2, by omega⟩ (16 * (n + 1)) (by omega)

private theorem setup_granted {s : State} (entry : Entry s) {e : Access} (seen : e ∈ setupTrace s) :
    BodyGranted s e := by
  simp only [setupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with (rfl | rfl) | saves
  · have grant := push_grant entry 0 0 (by decide)
    change BodyGranted s ⟨s.pc + 0#64, none, some ((stack s).base + 0#64, 16)⟩ at grant
    simpa only [BitVec.add_zero] using grant
  · exact plain entry 1
  · exact save_granted entry 5 (by decide) saves

private theorem initial_granted {s : State} (entry : Entry s) {e : Access} (seen : e ∈ initialTrace s) :
    BodyGranted s e := by
  simp only [initialTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · exact plain entry 7
  · exact plain entry 8
  · exact plain entry 9
  · apply site_grant entry 10 _ _ _ (by simp)
    intro a width obs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj obs)
    exact ⟨.inr (.inl (fun j hj => offset_in entry.lengthValid hj)), entry.lengthRead⟩
  · apply site_grant entry 11 _ _ _ (by simp)
    intro a width obs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj obs)
    exact ⟨.inr (.inr (fun j hj => offset_in entry.sizeValid hj)), entry.sizeRead⟩

private theorem capacity_granted {s : State} (entry : Entry s) {e : Access} (seen : e ∈ capacityTrace s) :
    BodyGranted s e := by
  rw [capacityTrace, List.mem_append] at seen
  rcases seen with head | branches
  · simp only [entryTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with (setup | reads) | rfl | rfl
    · exact setup_granted entry setup
    · exact initial_granted entry reads
    · exact plain entry 12
    · exact plain entry 13
  · unfold compareTrace at branches
    split at branches
    · contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at branches
      rcases branches with rfl | rfl
      · exact plain entry 14
      · exact plain entry 15

private theorem output_header_valid {s : State} (entry : Entry s) (fits : Fits s) :
    (outputHeader s).Valid := by
  have bound : (bufferRoot s).toNat + bufferSize s ≤ 2^64 := entry.bufferValid
  have room : 24 + originSize s ≤ bufferSize s := fits
  change (bufferRoot s + 8#64).toNat + 16 ≤ 2^64
  rw [BitVec.toNat_add_of_lt (show (bufferRoot s).toNat + 8 < 2^64 by omega)]
  change (bufferRoot s).toNat + 8 + 16 ≤ 2^64
  omega

private theorem header_grant {s : State} (entry : Entry s) (fits : Fits s) (i : Site)
    (off : Nat) (fit : off + 8 ≤ 16) :
    BodyGranted s (event s.pc i none (some ((outputHeader s).base + BitVec.ofNat 64 off, 8))) := by
  apply site_grant entry i _ _ (by simp)
  intro a width obs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj obs)
  refine ⟨.inr (group_span (output_header_valid entry fits) (offset := off) (width := 8) fit), ?_⟩
  change s.mem.canWrite (bufferRoot s + BitVec.ofNat 64 8 + BitVec.ofNat 64 off) 8 = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h : 24 + originSize s ≤ bufferSize s := fits
  exact slice_write s.mem (bufferRoot s) (bufferSize s) (8 + off) 8 entry.bufferWrite (by omega)

private theorem payload_granted {s : State} (entry : Entry s) (fits : Fits s) {e : Access}
    (seen : e ∈ payloadTrace s) : BodyGranted s e := by
  simp only [payloadTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain entry 16
  · have allowed := header_grant entry fits 17 0 (by decide)
    change BodyGranted s (event s.pc 17 none (some (bufferRoot s + 8#64 + 0#64, 8))) at allowed
    simpa only [BitVec.add_zero] using allowed
  · have allowed := header_grant entry fits 18 8 (by decide)
    change BodyGranted s (event s.pc 18 none (some (bufferRoot s + 8#64 + 8#64, 8))) at allowed
    simpa only [BitVec.add_assoc] using allowed
  · exact plain entry 19
  · exact plain entry 20
  · exact plain entry 21

private theorem restore_granted {s : State} (entry : Entry s) (n : Nat) (fit : n < 5) :
    BodyGranted s (restoreEvent s n) :=
  pop_grant entry (restoreSite n) (8 * (2 * (5 - n))) (by omega)

private theorem finish_granted {s : State} (entry : Entry s) {e : Access} (seen : e ∈ finishTrace s) :
    BodyGranted s e := by
  simp only [finishTrace, restoreTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at seen
  rcases seen with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl | rfl
  · exact restore_granted entry 0 (by decide)
  · exact restore_granted entry 1 (by decide)
  · exact restore_granted entry 2 (by decide)
  · exact restore_granted entry 3 (by decide)
  · exact restore_granted entry 4 (by decide)
  · have allowed := pop_grant entry 29 0 (by decide)
    change BodyGranted s (event s.pc 29 (some ((stack s).base + 0#64, 16))) at allowed
    simpa only [BitVec.add_zero] using allowed
  · exact plain entry 30

private theorem body_granted {s : State} (entry : Entry s) {e : Access} (seen : e ∈ (expectedTrace s).body) :
    BodyGranted s e := by
  unfold expectedTrace at seen
  by_cases fits : Fits s
  · rw [if_pos fits] at seen
    simp only [Transcript.body, successTrace, beforeCopyTrace, afterCopyTrace, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with ((cap | payload) | rfl) | rfl | final
    · exact capacity_granted entry cap
    · exact payload_granted entry fits payload
    · exact plain entry 22
    · exact plain entry 23
    · exact finish_granted entry final
  · rw [if_neg fits] at seen
    simp only [Transcript.body, shortTrace, List.append_nil, List.mem_append] at seen
    exact seen.elim (capacity_granted entry) (finish_granted entry)

private theorem copy_granted {s : State} (entry : Entry s) (fits : Fits s)
    {e : Discv5.Copy.ARM64.Observation} (seen : e ∈ copyTrace s) : CopyGranted s e := by
  obtain ⟨code, reads, writes⟩ := Discv5.Copy.ARM64.callFacts seen
  refine ⟨fun i hi => within_region _ entry.copyValid (code.code_byte hi), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, pc, _⟩ := code
    rw [pc]
    exact allPerm_byte (entry.copyLoaded j).2.1 hi
  · intro a w read
    refine ⟨fun i hi => within_region _ entry.originValid (reads a w read i hi), ?_⟩
    intro i hi
    obtain ⟨j, start, eq⟩ := reads a w read i hi
    rw [eq]
    exact read_slice s.mem _ _ _ _ entry.originRead (by omega)
  · intro a w write
    refine ⟨fun i hi => within_region _ (payload_valid entry fits) (writes a w write i hi), ?_⟩
    intro i hi
    obtain ⟨j, start, eq⟩ := writes a w write i hi
    rw [eq]
    change s.mem.canWrite (bufferRoot s + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) 1 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : 24 + originSize s ≤ bufferSize s := fits
    change j < originSize s at start
    exact slice_write s.mem (bufferRoot s) (bufferSize s) (24 + j) 1 entry.bufferWrite (by omega)

theorem memory_grants (copy : CheckedCopy) : requirements.memorySafety := by
  intro s t trace entry actual
  have frame := (checked_contract copy entry actual).2.1
  rw [trace_exact copy entry actual]
  refine ⟨fun _ => body_granted entry, ?_, frame.perms⟩
  intro e seen
  unfold expectedTrace at seen
  by_cases fits : Fits s
  · rw [if_pos fits] at seen
    exact copy_granted entry fits seen
  · rw [if_neg fits] at seen
    contradiction

end Discv5.LocalRecord.ARM64
