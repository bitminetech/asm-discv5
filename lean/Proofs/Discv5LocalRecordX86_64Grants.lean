import Proofs.Discv5LocalRecordX86_64Public

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 950000

private theorem site_code {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    ∀ k < instructions[i]!.len, (callerCode s).Contains (sitePC s.rip i + BitVec.ofNat 64 k) ∧
      g.executable (sitePC s.rip i + BitVec.ofNat 64 k) := by
  intro k hk
  have bound : ∀ j : Site, offsets[j]! + instructions[j]!.len ≤ 95 := by decide +kernel
  have h := group_span (entry.codeValid (callerCode s) (by simp [textRegions])) (off := offsets[i]!)
    (n := instructions[i]!.len) (bound i) k hk
  exact ⟨h, (entry.codeGrant (callerCode s) (by simp [textRegions]) _ h).1⟩

private theorem plain_granted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    BodyGranted g s (plain s i) :=
  ⟨site_code entry i, by simp [plain], by simp [plain]⟩

private theorem stack_write_granted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site)
    (m : Nat) (positive : 0 < m) (fit : m ≤ 8) :
    BodyGranted g s (writeAccess s i (spillAddress s m)) := by
  refine ⟨site_code entry i, by simp [writeAccess, plain], ?_⟩
  intro a w same j hj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  have hit := spill_span entry positive fit j hj
  exact ⟨.inl hit, (entry.stackGrant _ hit).2.1⟩

private theorem stack_read_granted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site)
    (m : Nat) (positive : 0 < m) (fit : m ≤ 8) :
    BodyGranted g s (readAccess s i (spillAddress s m)) := by
  refine ⟨site_code entry i, ?_, by simp [readAccess, plain]⟩
  intro a w same j hj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  have hit := spill_span entry positive fit j hj
  exact ⟨⟨stack s, List.mem_cons_self, hit⟩, (entry.stackGrant _ hit).1⟩

private theorem source_read_granted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site)
    (r : Region) (listed : r ∈ sources s) (width : r.size = 8) :
    BodyGranted g s (readAccess s i r.base) := by
  refine ⟨site_code entry i, ?_, by simp [readAccess, plain]⟩
  intro a w same j hj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  have hit := offset_in (entry.inputValid r listed) (by omega : j < r.size)
  exact ⟨⟨r, List.mem_cons_of_mem _ listed, hit⟩, (entry.inputGrant r listed _ hit).1⟩

private theorem spill_granted {g : Grants} {s : Cpu} (entry : Entry g s) (m : Nat) (fit : m < 6) :
    BodyGranted g s (spillEvent s m) := by
  have shape : spillEvent s m = writeAccess s ⟨m, by omega⟩ (spillAddress s (m + 1)) := by
    have casesM : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases casesM with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [shape]
  exact stack_write_granted entry _ (m + 1) (by omega) (by omega)

private theorem spills_granted {g : Grants} {s : Cpu} (entry : Entry g s) (m : Nat) (fit : m ≤ 6)
    {e : Access} (seen : e ∈ spillTrace s m) : BodyGranted g s e := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    simp only [spillTrace, List.mem_append, List.mem_singleton] at seen
    rcases seen with earlier | rfl
    · exact ih (by omega) earlier
    · exact spill_granted entry m (by omega)

private theorem header_granted {g : Grants} {s : Cpu} (entry : Entry g s) {e : Access}
    (seen : e ∈ headerTrace s) : BodyGranted g s e := by
  simp only [headerTrace, prepareTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with ((spills | rfl) | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
  · exact spills_granted entry 6 (by decide) spills
  · exact plain_granted entry 6
  · exact plain_granted entry 7
  · exact plain_granted entry 8
  · exact plain_granted entry 9
  · exact source_read_granted entry 10 (lengthLoan s) (by simp [sources]) rfl
  · exact source_read_granted entry 11 (sizeLoan s) (by simp [sources]) rfl
  · exact plain_granted entry 12
  · exact plain_granted entry 13

private theorem capacity_granted {g : Grants} {s : Cpu} (entry : Entry g s) {e : Access}
    (seen : e ∈ capacityTrace s) : BodyGranted g s e := by
  rw [capacityTrace, List.mem_append] at seen
  rcases seen with head | query
  · exact header_granted entry head
  · unfold compareTrace at query
    split at query
    · contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at query
      rcases query with rfl | rfl
      · exact plain_granted entry 14
      · exact plain_granted entry 15

private theorem header_valid {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) : (outputHeader s).Valid := by
  have outer : (bufferRoot s).toNat + bufferSize s ≤ 2^64 := entry.bufferValid
  have room : 24 + originSize s ≤ bufferSize s := fits
  change (bufferRoot s + 8#64).toNat + 16 ≤ 2^64
  rw [BitVec.toNat_add_of_lt (show (bufferRoot s).toNat + 8 < 2^64 by omega)]
  change (bufferRoot s).toNat + 8 + 16 ≤ 2^64
  omega

private theorem header_write_granted {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s)
    (i : Site) (off : Nat) (within : off + 8 ≤ 16) :
    BodyGranted g s (writeAccess s i ((outputHeader s).base + BitVec.ofNat 64 off)) := by
  refine ⟨site_code entry i, by simp [writeAccess, plain], ?_⟩
  intro a w same j hj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  refine ⟨.inr (group_span (header_valid entry fits) (off := off) (n := 8) within j hj),
    (entry.bufferGrant _ ?_).1⟩
  change (bufferLoan s).Contains (bufferRoot s + BitVec.ofNat 64 8 + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have room : 24 + originSize s ≤ bufferSize s := fits
  exact offset_in entry.bufferValid (by change 8 + (off + j) < bufferSize s; omega)

private theorem payload_granted {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s)
    {e : Access} (seen : e ∈ payloadTrace s) : BodyGranted g s e := by
  simp only [payloadTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := header_write_granted entry fits 16 0 (by decide)
    change BodyGranted g s (writeAccess s 16 (bufferRoot s + 8#64 + 0#64)) at h
    simpa only [BitVec.add_zero] using h
  · have h := header_write_granted entry fits 17 8 (by decide)
    change BodyGranted g s (writeAccess s 17 (bufferRoot s + 8#64 + 8#64)) at h
    simpa only [BitVec.add_assoc] using h
  · exact plain_granted entry 18
  · exact plain_granted entry 19
  · exact plain_granted entry 20
  · exact stack_write_granted entry 21 8 (by decide) (by decide)

private theorem restore_granted {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fit : n < 6) :
    BodyGranted g s (popEvent s n) := by
  have h : popEvent s n = readAccess s ⟨24 + n, by omega⟩ (spillAddress s (6 - n)) := by
    have split : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases split with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [h]
  exact stack_read_granted entry _ (6 - n) (by omega) (by omega)

private theorem pops_granted {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fit : n ≤ 6)
    {e : Access} (seen : e ∈ popTrace s n) : BodyGranted g s e := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [popTrace, List.mem_append, List.mem_singleton] at seen
    rcases seen with earlier | rfl
    · exact ih (by omega) earlier
    · exact restore_granted entry n (by omega)

private theorem return_granted {g : Grants} {s : Cpu} (entry : Entry g s) {e : Access}
    (seen : e ∈ returnTrace s) : BodyGranted g s e := by
  simp only [returnTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with (rfl | pops) | rfl
  · exact plain_granted entry 23
  · exact pops_granted entry 6 (by decide) pops
  · exact source_read_granted entry 30 (returnSlot s) (by simp [sources]) rfl

private theorem body_granted {g : Grants} {s : Cpu} (entry : Entry g s) {e : Access}
    (seen : e ∈ (expectedTrace s).body) : BodyGranted g s e := by
  unfold expectedTrace at seen
  by_cases fits : Fits s
  · rw [if_pos fits] at seen
    simp only [Transcript.body, successTrace, beforeCopyTrace, afterCopyTrace, List.mem_append,
      List.mem_cons] at seen
    rcases seen with (capacity | payload) | rfl | final
    · exact capacity_granted entry capacity
    · exact payload_granted entry fits payload
    · exact plain_granted entry 22
    · exact return_granted entry final
  · rw [if_neg fits] at seen
    simp only [shortTrace, Transcript.body, List.append_nil, List.mem_append] at seen
    exact seen.elim (capacity_granted entry) (return_granted entry)

theorem nested_granted {g : Grants} {s : Cpu} (copy : CheckedCopy) (entry : Entry g s) (fits : Fits s)
    {e : Discv5.Copy.X86_64.Observation} (seen : e ∈ copyTrace s) : CopyGranted g s e := by
  have points := (copy.memorySafety g _ _ _ (copy_entry entry fits) (exact_copy entry fits)).1 e seen
  refine ⟨points.1, ?_, points.2.2⟩
  intro a w read i hi
  obtain ⟨hit, owned⟩ := points.2.1 a w read i hi
  exact ⟨hit.elim Or.inl (fun h => .inr (copy_slot_subset s _ h)), owned⟩

theorem memory_grants (copy : CheckedCopy) : requirements.memorySafety := by
  intro g s t trace entry actual
  rw [trace_exact copy entry actual]
  refine ⟨fun _ => body_granted entry, ?_⟩
  intro e seen
  unfold expectedTrace at seen
  by_cases fits : Fits s
  · rw [if_pos fits] at seen
    exact nested_granted copy entry fits seen
  · rw [if_neg fits] at seen
    contradiction

end Discv5.LocalRecord.X86_64
