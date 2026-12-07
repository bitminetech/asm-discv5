import Proofs.Discv5ActionARM64Run

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

abbrev ReadLoans (s : State) (a : Address) (n : Nat) : Prop :=
  ContainsSpan (scratchLoan s) a n ∨ ContainsSpan (loan s) a n ∨ ContainsSpan (frame s) a n

abbrev WriteLoans (s : State) (a : Address) (n : Nat) : Prop :=
  s.mem.canWrite a n = true ∧ (ContainsSpan (loan s) a n ∨ ContainsSpan (frame s) a n)

theorem grant {actual : Nat} {s : State} (entry : Entry actual s) (i : Fin 35)
    (r w : Option (Address × Nat)) (read : ∀ a n, r = some (a, n) → ReadLoans s a n)
    (write : ∀ a n, w = some (a, n) → WriteLoans s a n) : BodyGranted s ⟨sitePC s.pc i, r, w⟩ := by
  refine ⟨(entry.callerImage i).2.1, ?_, read, write⟩
  exact group_span entry.callerValid (offset := 4 * i.val) (width := 4)
    (by change 4 * i.val + 4 ≤ 140; have := i.isLt; omega)

theorem plain_grant {actual : Nat} {s : State} (entry : Entry actual s) (i : Fin 35) : BodyGranted s (plain s i) :=
  grant entry i none none (by simp) (by simp)

private theorem stack_grant {actual : Nat} {s : State} (entry : Entry actual s) (off width : Nat) (fit : off + width ≤ 96) :
    WriteLoans s ((frame s).base + BitVec.ofNat 64 off) width :=
  ⟨slice_write s.mem (frame s).base 96 off width entry.stackWritable fit,
    .inr (group_span (stack_ok entry) fit)⟩

private theorem frame_entry_grant {actual : Nat} {s : State} (entry : Entry actual s) :
    BodyGranted s ⟨s.pc, none, some ((frame s).base, 16)⟩ := by
  have h := grant entry 0 none (some ((frame s).base + BitVec.ofNat 64 0, 16)) (by simp) (by
    intro a n same
    cases same
    exact stack_grant entry 0 16 (by decide))
  simpa only [sitePC, show BitVec.ofNat 64 (4 * (0 : Fin 35).val) = 0#64 from rfl,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

private theorem save_grant {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (fit : n ≤ 5) :
    ∀ event ∈ saveTrace s n, BodyGranted s event := by
  induction n with
  | zero => simp [saveTrace]
  | succ n ih =>
    intro e hit
    simp only [saveTrace, List.mem_append, List.mem_singleton] at hit
    rcases hit with h | rfl
    · exact ih (by omega) e h
    · exact grant entry ⟨n + 2, by omega⟩ none _ (by simp) (by
        intro a width matchEvent
        cases matchEvent
        exact stack_grant entry (16 * (n + 1)) 16 (by omega))

private theorem setup_grants {actual : Nat} {s : State} (entry : Entry actual s) :
    ∀ e ∈ setupTrace s, BodyGranted s e := by
  intro e hit
  simp only [setupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl) | rest
  · exact frame_entry_grant entry
  · exact plain_grant entry 1
  · exact save_grant entry 5 (by decide) e rest

private theorem size_read_span {actual : Nat} {s : State} (entry : Entry actual s) : ContainsSpan (loan s) (buffer s) 8 := by
  have enough := entry.usedFits
  rw [← entry.sizeHeader] at enough
  change 24 + used s ≤ capacity s at enough
  have fit : 0 + 8 ≤ (loan s).size := by change 8 ≤ capacity s; omega
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using group_span (borrow_valid entry) fit

private theorem count_read_span {actual : Nat} {s : State} (entry : Entry actual s) : ContainsSpan (loan s) (countField s) 8 := by
  have enough := entry.usedFits
  rw [← entry.sizeHeader] at enough
  change 24 + used s ≤ capacity s at enough
  exact group_span (borrow_valid entry) (offset := 16) (by change 24 ≤ capacity s; omega)

private theorem load_grants {actual : Nat} {s : State} (entry : Entry actual s) : ∀ e ∈ loadTrace s, BodyGranted s e := by
  intro e h
  simp only [loadTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_grant entry 7
  · exact plain_grant entry 8
  · exact plain_grant entry 9
  · apply grant entry 10 _ none
    · intro a n eq
      cases eq
      have valid := scratch_valid entry
      exact .inl (by intro i hi; exact offset_in valid hi)
    · simp
  · exact grant entry 11 _ none (by rintro a n ⟨⟩; exact .inr (.inl (count_read_span entry))) (by simp)
  · exact grant entry 12 _ none (by rintro a n ⟨⟩; exact .inr (.inl (size_read_span entry))) (by simp)
  · exact plain_grant entry 13
  · exact plain_grant entry 14
  · exact plain_grant entry 15
  · exact plain_grant entry 16

theorem prelude_grant {actual : Nat} {s : State} (entry : Entry actual s) : ∀ e ∈ preludeTrace s, BodyGranted s e := by
  intro e hit
  simp only [preludeTrace, List.mem_append, List.mem_singleton] at hit
  rcases hit with (setup | load) | rfl
  · exact setup_grants entry e setup
  · exact load_grants entry e load
  · exact plain_grant entry 17

theorem reserve_grant {actual : Nat} {s : State} (entry : Entry actual s) : ∀ e ∈ reserveTrace s, BodyGranted s e := by
  intro e h
  simp only [reserveTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_grant entry 18
  · exact plain_grant entry 19
  · exact plain_grant entry 20
  · apply grant entry 21 none _ (by simp)
    rintro a width ⟨⟩
    have fit := entry.usedFits
    change 24 + used s ≤ actual at fit
    exact ⟨slice_write s.mem (buffer s) actual 16 8 entry.bufferWritable (by omega), .inl (count_read_span entry)⟩
  · exact plain_grant entry 22
  · exact plain_grant entry 23
  · exact plain_grant entry 24

theorem emit_grant {actual : Nat} {s : State} (entry : Entry actual s) (space : size s ≤ available s) :
    ∀ e ∈ emitTrace s, BodyGranted s e := by
  intro e h
  simp only [emitTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · apply grant entry 25 none _ (by simp)
    rintro a width ⟨⟩
    have covered := header_piece entry space 0 (by decide)
    have writable := header_write entry (MemoryFrame.refl s) space 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (⟨writable, .inl covered⟩ : WriteLoans s (output s + BitVec.ofNat 64 0) 8)
  · apply grant entry 26 none _ (by simp)
    rintro a width ⟨⟩
    exact ⟨header_write entry (MemoryFrame.refl s) space 8 (by decide), .inl (header_piece entry space 8 (by decide))⟩
  · exact plain_grant entry 27

private theorem restore_grant {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (fit : n ≤ 5) :
    ∀ e ∈ restoreTrace s n, BodyGranted s e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    intro e found
    simp only [restoreTrace, List.mem_append, List.mem_singleton] at found
    rcases found with earlier | rfl
    · exact ih (by omega) e earlier
    · apply grant entry ⟨28 + n, by omega⟩ _ none
      · rintro a width ⟨⟩
        exact .inr (.inr (group_span (stack_ok entry) (offset := 16 * (5 - n)) (by change 16 * (5 - n) + 16 ≤ 96; omega)))
      · simp

theorem return_grant {actual : Nat} {s : State} (entry : Entry actual s) : ∀ e ∈ returnTrace s, BodyGranted s e := by
  intro e found
  simp only [returnTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with earlier | rfl | rfl
  · exact restore_grant entry 5 (by decide) e earlier
  · apply grant entry 33 _ none
    · rintro a width ⟨⟩
      exact .inr (.inr (by intro i hi; exact offset_in (stack_ok entry) (by change i < 96; omega)))
    · simp
  · exact plain_grant entry 34

theorem child_grant (callee : Equal Discv5.Zero.ARM64.requirements) {actual : Nat} {s t : State}
    {trace : List Discv5.Zero.ARM64.Observation} (entry : Entry actual s) (space : size s ≤ available s)
    (run : Discv5.Zero.ARM64.Completed (calleeEntry s) t trace) : ∀ e ∈ trace, ChildGranted s e := by
  intro e hit
  have bound := (callee.memorySafety _ _ _ (zero_entry entry space) run).1 e hit
  obtain ⟨_, fetch, data⟩ := bound
  have mem := counted_frame entry
  have code : ContainsSpan (calleeCode s) e.pc 4 := by
    intro i hi
    obtain ⟨⟨j, within, eq⟩, _⟩ := fetch i hi
    rw [eq]
    exact offset_in entry.childValid within
  have exec : s.mem.canExec e.pc 4 = true := by
    have byte (i : Nat) (fit : i < 4) : s.mem.canExec (e.pc + BitVec.ofNat 64 i) 1 = true := by
      have h := (fetch i fit).2
      change (counted s).canExec _ 1 = true at h
      unfold Memory.canExec at h ⊢
      rwa [write_permission _ _ _ _ mem.permissions] at h
    unfold Memory.canExec at byte ⊢
    have safe (a : Address) (n : Nat) (grants : ∀ i < n, s.mem.allPerm (·.x) (a + BitVec.ofNat 64 i) 1 = true) :
        s.mem.allPerm (·.x) a n = true := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih =>
        simp only [Memory.allPerm, Bool.and_eq_true]
        refine ⟨?_, ih _ ?_⟩
        · simpa [Memory.allPerm] using grants 0 (by omega)
        · intro i hi
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact grants (1 + i) (by omega)
    exact safe _ 4 byte
  refine ⟨exec, code, ?_⟩
  intro a n isWrite
  have range (i : Nat) (hi : i < n) := data a n isWrite i hi
  have grantBytes (i : Nat) (hi : i < n) : s.mem.canWrite (a + BitVec.ofNat 64 i) 1 = true := by
    have h := (range i hi).2
    change (counted s).canWrite _ 1 = true at h
    unfold Memory.canWrite at h ⊢
    rwa [write_permission _ _ _ _ mem.permissions] at h
  have safe (origin : Address) (width : Nat) (bytes : ∀ i < width, s.mem.canWrite (origin + BitVec.ofNat 64 i) 1 = true) :
      s.mem.canWrite origin width = true := by
    induction width generalizing origin with
    | zero => rfl
    | succ width ih =>
      unfold Memory.canWrite at bytes ⊢
      simp only [Memory.allPerm, Bool.and_eq_true]
      refine ⟨?_, ih _ ?_⟩
      · simpa [Memory.allPerm] using bytes 0 (by omega)
      · intro i hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact bytes (1 + i) (by omega)
  refine ⟨safe a n grantBytes, ?_⟩
  intro i hi
  obtain ⟨⟨j, fits, same⟩, _⟩ := range i hi
  change a + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 j at same
  rw [same]
  exact allocated_output entry space j fits

end Discv5.Action.ARM64
