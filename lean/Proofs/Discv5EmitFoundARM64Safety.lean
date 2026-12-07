import Proofs.Discv5EmitFoundARM64Deterministic
import Proofs.Discv5ActionARM64Safety

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC group_span slice_write)
open Discv5.Bucket.ARM64 (Access offset_in setupTrace saveTrace)

set_option maxRecDepth 5000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

theorem grant {actual : Nat} {s : State} (entry : Entry actual s) (i : Site)
    (read write : Option (Address × Nat))
    (rd : ∀ a w, read = some (a,w) → (span (stack s) a w ∨ span (headerLoan s) a w) ∧ s.mem.canRead a w = true)
    (wr : ∀ a w, write = some (a,w) → (span (stack s) a w ∨ span (actionBytes s) a w) ∧ s.mem.canWrite a w = true) :
    BodyGranted s ⟨sitePC s.pc i, read, write⟩ := by
  refine ⟨(entry.callerImage i).2.1, ?_, rd, wr⟩
  exact group_span (entry.codeValid (callerCode s) (by simp [imageRegions])) (offset := 4 * i.val) (width := 4)
    (by change 4 * i.val + 4 ≤ 140; have := i.isLt; omega)

theorem plain_grant {actual : Nat} {s : State} (entry : Entry actual s) (i : Site) : BodyGranted s (plain s i) :=
  grant entry i none none (by simp) (by simp)

private theorem header_grant {actual : Nat} {s : State} (entry : Entry actual s) (i : Site)
    (address : Address) (covers : span (headerLoan s) address 8)
    (granted : s.mem.canRead address 8 = true) :
    BodyGranted s ⟨sitePC s.pc i, some (address,8), none⟩ := by
  refine grant entry i (some (address,8)) none ?_ (by simp)
  rintro a w ⟨⟩
  exact ⟨.inr covers, granted⟩

private theorem stack_store {actual : Nat} {s : State} (entry : Entry actual s) (i : Site)
    (off : Nat) (fit : off + 16 ≤ 96) :
    BodyGranted s ⟨sitePC s.pc i, none, some ((stack s).base + BitVec.ofNat 64 off, 16)⟩ := by
  apply grant entry i _ _ (by simp)
  rintro a width ⟨⟩
  exact ⟨.inl (group_span (stack_valid entry) fit), slice_write s.mem (stack s).base 96 off 16 entry.stackWrite fit⟩

private theorem stack_load {actual : Nat} {s : State} (entry : Entry actual s) (i : Site)
    (off : Nat) (fit : off + 16 ≤ 96) :
    BodyGranted s ⟨sitePC s.pc i, some ((stack s).base + BitVec.ofNat 64 off, 16), none⟩ := by
  apply grant entry i _ _ _ (by simp)
  rintro a width ⟨⟩
  refine ⟨.inl (group_span (stack_valid entry) fit), ?_⟩
  apply Discv5.Bucket.ARM64.read_from_byte_grants
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead (off + j) (by omega)

private theorem saves_granted {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (fits : n ≤ 5) :
    ∀ e ∈ saveTrace s n, BodyGranted s e := by
  induction n with
  | zero => simp [saveTrace]
  | succ n ih =>
    intro e hit
    simp only [saveTrace, List.mem_append, List.mem_singleton] at hit
    rcases hit with first | rfl
    · exact ih (by omega) e first
    · exact stack_store entry ⟨n+2, by omega⟩ (16*(n+1)) (by omega)

theorem enter_granted {actual : Nat} {s : State} (entry : Entry actual s) : ∀ e ∈ enterTrace s, BodyGranted s e := by
  intro e hit
  simp only [enterTrace, setupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ((rfl | rfl) | saved) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simpa only [sitePC, show BitVec.ofNat 64 (4 * (0 : Site).val) = 0#64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stack_store entry 0 0 (by decide)
  · exact plain_grant entry 1
  · exact saves_granted entry 5 (by decide) e saved
  · exact plain_grant entry 7
  · exact plain_grant entry 8
  · exact plain_grant entry 9
  · exact header_grant entry 10 (lengthField s) (length_in_header entry) entry.lengthRead
  · exact plain_grant entry 11
  · exact plain_grant entry 12
  · exact plain_grant entry 13
  · exact plain_grant entry 14

theorem payload_granted {actual : Nat} {s v : State} (entry : Entry actual s) (fits : Fits s)
    (out : v.readReg64 .x0 = (actionBytes s).base) :
    ∀ e ∈ payloadTrace s v, BodyGranted s e := by
  intro e hit
  simp only [payloadTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_grant entry 15
  · exact plain_grant entry 16
  · apply grant entry 17 _ _ (by simp)
    rintro a w ⟨⟩
    rw [out]
    have required := (record_length_bounds (cachedLength s)).1
    refine ⟨.inr (group_span (action_extent_valid entry fits) (offset := 48) (by
      change 48 + 8 ≤ length (cachedLength s)
      omega)), ?_⟩
    have extent := available_extent entry fits
    change s.mem.canWrite (Discv5.Action.ARM64.buffer s +
      BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.ARM64.used s) + BitVec.ofNat 64 48) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slice_write s.mem (Discv5.Action.ARM64.buffer s) actual _ 8 entry.bufferWrite (by omega)
  · exact plain_grant entry 18
  · exact plain_grant entry 19
  · exact plain_grant entry 20
  · exact plain_grant entry 21
  · exact plain_grant entry 22

theorem record_granted {actual : Nat} {s : State} (entry : Entry actual s) :
    ∀ e ∈ recordTrace s, BodyGranted s e := by
  intro e hit
  simp only [recordTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl
  · exact plain_grant entry 23
  · exact header_grant entry 24 (offsetField s)
      (fun j fit => offset_in (header_valid entry) (by change j < 16; omega)) entry.offsetRead
  · exact plain_grant entry 25
  · exact plain_grant entry 26
  · exact plain_grant entry 27

private theorem restores_granted {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (fits : n ≤ 5) :
    ∀ e ∈ restoreTrace s n, BodyGranted s e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    intro e hit
    simp only [restoreTrace, List.mem_append, List.mem_singleton] at hit
    rcases hit with first | rfl
    · exact ih (by omega) e first
    · have eq : 8 * (2 * (5 - n)) = 16 * (5 - n) := by omega
      unfold restoreEvent Discv5.Bucket.ARM64.slot
      rw [eq]
      exact stack_load entry (restoreSite n) (16*(5-n)) (by omega)

theorem finish_granted {actual : Nat} {s : State} (entry : Entry actual s) :
    ∀ e ∈ finishTrace s, BodyGranted s e := by
  intro e hit
  simp only [finishTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with earlier | rfl | rfl
  · exact restores_granted entry 5 (by decide) e earlier
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stack_load entry 33 0 (by decide)
  · exact plain_grant entry 34

end Discv5.EmitFound.ARM64
