import Proofs.Discv5CandidateFindARM64Boundary

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.ARM64 (setupTrace saveTrace offset_in slot read_from_byte_grants)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

theorem sizedSpan {r : Region} (ok : r.Valid) {off width : Nat} (fits : off + width ≤ r.size) :
    span r (r.base + BitVec.ofNat 64 off) width := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in ok (by omega)

theorem caller_grant {s : State} (entry : Entry s) (site : Site)
    (read write : Option (Address × Nat))
    (allowedRead : ∀ a n, read = some (a, n) →
      s.mem.canRead a n = true ∧ (span (stack s) a n ∨ span (tableLoan s) a n ∨ span (needleLoan s) a n))
    (allowedWrite : ∀ a n, write = some (a, n) →
      s.mem.canWrite a n = true ∧ span (stack s) a n) :
    Granted s ⟨sitePC s.pc site, read, write⟩ := by
  have bounded := site.isLt
  exact ⟨(entry.callerImage site).2.1, .inl (sizedSpan entry.callerValid
    (off := 4 * site.val) (by change 4 * site.val + 4 ≤ 132; omega)), allowedRead, allowedWrite⟩

theorem plain_grant {s : State} (entry : Entry s) (site : Site) :
    Granted s (event s.pc site) := caller_grant entry site none none (by simp) (by simp)

theorem stack_write {s : State} (entry : Entry s) {off width : Nat} (fits : off + width ≤ 96) :
    s.mem.canWrite ((stack s).base + BitVec.ofNat 64 off) width = true ∧
      span (stack s) ((stack s).base + BitVec.ofNat 64 off) width :=
  ⟨stack_grant entry [] off width fits, sizedSpan (stack_valid entry) fits⟩

theorem stack_read {s : State} (entry : Entry s) {off width : Nat} (fits : off + width ≤ 96) :
    s.mem.canRead ((stack s).base + BitVec.ofNat 64 off) width = true ∧
      span (stack s) ((stack s).base + BitVec.ofNat 64 off) width := by
  refine ⟨read_from_byte_grants _ _ _ ?_, sizedSpan (stack_valid entry) fits⟩
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead _ (by omega)

theorem setup_grant {s : State} (entry : Entry s) :
    ∀ e ∈ setupTrace s, Granted s e := by
  have pushFirst : Granted s ⟨s.pc, none, some ((stack s).base, 16)⟩ := by
    have yes := caller_grant entry 0 none (some ((stack s).base + BitVec.ofNat 64 0, 16))
      (by simp) (by
        intro a w h
        cases h
        exact stack_write entry (off := 0) (width := 16) (by decide))
    simpa only [sitePC, show (BitVec.ofNat 64 (4 * (0 : Site).val)) = 0#64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using yes
  have saves (n : Nat) (fit : n ≤ 5) : ∀ e ∈ saveTrace s n, Granted s e := by
    induction n with
    | zero => simp [saveTrace]
    | succ n ih =>
      intro e found
      simp only [saveTrace, List.mem_append, List.mem_singleton] at found
      rcases found with earlier | rfl
      · exact ih (by omega) e earlier
      · exact caller_grant entry ⟨n + 2, by omega⟩ none _ (by simp) (by
          intro a w h
          cases h
          exact stack_write entry (off := 16 * (n + 1)) (width := 16) (by omega))
  intro e found
  simp only [setupTrace, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at found
  rcases found with (rfl | rfl) | earlier
  · exact pushFirst
  · exact plain_grant entry 1
  · exact saves 5 (by decide) e earlier

theorem prepare_grant {s : State} (entry : Entry s) :
    ∀ e ∈ prepareTrace s, Granted s e := by
  intro e found
  simp only [prepareTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with init | rfl | rfl | rfl
  · exact setup_grant entry e init
  · exact plain_grant entry 7
  · exact plain_grant entry 8
  · exact plain_grant entry 9

theorem guard_grant {s : State} (entry : Entry s) : ∀ e ∈ guardTrace s, Granted s e := by
  intro e found
  simp only [guardTrace, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl
  · apply caller_grant entry 10 (some (countAddress s, 8)) none _ (by simp)
    intro a n h
    cases h
    exact ⟨entry.countRead, .inr (.inl (count_span entry))⟩
  · exact plain_grant entry 11
  · exact plain_grant entry 12

private theorem child_pc (base left right : Address) (n : Nat) (e : Discv5.Model.ByteEqual.ARM64.Observation)
    (found : e ∈ Discv5.Model.ByteEqual.ARM64.callTrace base left right n) :
    ∃ j < 11, e.1 = base + BitVec.ofNat 64 (4 * j) := by
  open Discv5.Model.ByteEqual.ARM64 in
  induction n generalizing left right with
  | zero =>
    change e ∈ [(base, none), (base + 4, none), (base + 32, none), (base + 36, none), (base + 40, none)] at found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, (BitVec.add_zero base).symm⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨9, by decide, rfl⟩
    · exact ⟨10, by decide, rfl⟩
  | succ n ih =>
    change e ∈ [(base, none), (base + 4, none), (base + 8, some left), (base + 12, some right),
      (base + 16, none), (base + 20, none), (base + 24, none), (base + 28, none)] ++
      (callTrace base (left + 1) (right + 1) n).tail at found
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rest
    · exact ⟨0, by decide, (BitVec.add_zero base).symm⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ih _ _ (List.mem_of_mem_tail rest)

theorem compare_grant {s : State} (entry : Entry s) {i : Nat} (listed : i < count s) :
    ∀ e ∈ compareEvents s.pc (slotAddress (lookup s) i) (needle s), Granted s e := by
  intro e found
  unfold compareEvents at found
  obtain ⟨seen, member, rfl⟩ := List.mem_map.mp found
  obtain ⟨j, within, atPC⟩ := child_pc _ _ _ _ seen member
  have siteFit : j < Discv5.CandidateFind.Image.arm64Words.length := by
    change j < 33
    omega
  have calleeFit : j < Discv5.Model.ByteEqual.ARM64.instructions.length := within
  have pcGrant := (entry.calleeImage j calleeFit).2.1
  have area : span (calleeCode s) seen.1 4 := by
    rw [atPC]
    exact sizedSpan entry.calleeValid (off := 4 * j) (by change 4 * j + 4 ≤ 44; omega)
  refine ⟨atPC.symm ▸ pcGrant, .inr area, ?_, by simp⟩
  intro a n rd
  cases imp : seen.2 with
  | none => simp [imp] at rd
  | some address =>
    simp only [imp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at rd
    obtain ⟨rfl, rfl⟩ := rd
    have touched := List.mem_filterMap.mpr ⟨seen, member, imp⟩
    obtain ⟨byte, number, source | query⟩ :=
      (Discv5.Model.ByteEqual.ARM64.callTrace_read_footprint _ _ _ _ 32).mp touched
    · rw [source]
      exact ⟨entry.candidateRead i listed byte number, .inr (.inl (fun k hk => by
        have : k = 0 := by omega
        subst k
        simpa only [BitVec.add_zero] using table_byte entry (Nat.lt_of_lt_of_le listed entry.countLimit)
          (show byte < slotSize by unfold slotSize; omega)))⟩
    · rw [query]
      exact ⟨entry.needleRead byte number, .inr (.inr (sizedSpan entry.needleValid
        (off := byte) (by change byte + 1 ≤ 32; omega)))⟩

theorem probe_grant {s : State} (entry : Entry s) {i : Nat} (listed : i < count s) :
    ∀ e ∈ probeTrace s i, Granted s e := by
  intro e found
  unfold probeTrace at found
  rcases List.mem_append.mp found with leading | last
  · rcases List.mem_append.mp leading with leading | condition
    · rcases List.mem_append.mp leading with leading | child
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at leading
        rcases leading with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact plain_grant entry 13
        · exact plain_grant entry 14
        · exact plain_grant entry 15
        · exact plain_grant entry 16
        · exact plain_grant entry 17
        · exact plain_grant entry 18
        · exact plain_grant entry 19
      · exact compare_grant entry listed e child
    · rw [List.mem_singleton] at condition
      subst e
      exact plain_grant entry 20
  · split at last
    · rcases (by simpa using last : e = event s.pc 23 ∨ e = event s.pc 24) with rfl | rfl
      · exact plain_grant entry 23
      · exact plain_grant entry 24
    · rcases (by simpa using last : e = event s.pc 21 ∨ e = event s.pc 22) with rfl | rfl
      · exact plain_grant entry 21
      · exact plain_grant entry 22

theorem scan_grant {s : State} (entry : Entry s) (i fuel : Nat) (fit : i + fuel ≤ count s) :
    ∀ e ∈ scanTrace s i fuel, Granted s e := by
  induction fuel generalizing i with
  | zero =>
    intro e found
    rcases List.mem_append.mp found with check | zero
    · exact guard_grant entry e check
    · rw [List.mem_singleton] at zero
      exact zero.symm ▸ plain_grant entry 25
  | succ fuel ih =>
    intro e found
    unfold scanTrace at found
    rcases List.mem_append.mp found with header | later
    · rcases List.mem_append.mp header with check | body
      · exact guard_grant entry e check
      · exact probe_grant entry (by omega) e body
    · split at later
      · simp at later
      · exact ih (i + 1) (by omega) e later

theorem finish_grant {s : State} (entry : Entry s) :
    ∀ e ∈ finishTrace s, Granted s e := by
  have restore (n : Nat) (within : n ≤ 5) : ∀ e ∈ restoreTrace s n, Granted s e := by
    induction n with
    | zero => simp [restoreTrace]
    | succ n ih =>
      intro e found
      simp only [restoreTrace, List.mem_append, List.mem_singleton] at found
      rcases found with earlier | rfl
      · exact ih (by omega) e earlier
      · apply caller_grant entry (restoreSite n) (some (slot (stack s).base (2 * (5 - n)), 16)) none _ (by simp)
        intro a width h
        cases h
        have h := stack_read entry (off := 8 * (2 * (5 - n))) (width := 16) (by omega)
        exact ⟨h.1, .inl h.2⟩
  intro e found
  simp only [finishTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with earlier | rfl | rfl
  · exact restore 5 (by decide) e earlier
  · apply caller_grant entry 31 (some ((stack s).base, 16)) none _ (by simp)
    intro a n h
    cases h
    have h := stack_read entry (off := 0) (width := 16) (by decide)
    rw [BitVec.add_zero] at h
    exact ⟨h.1, .inl h.2⟩
  · exact plain_grant entry 32

theorem whole_grant {s : State} (entry : Entry s) : ∀ e ∈ wholeTrace s, Granted s e := by
  intro e found
  simp only [wholeTrace, List.mem_append] at found
  rcases found with (head | run) | tail
  · exact prepare_grant entry e head
  · exact scan_grant entry 0 (count s) (by omega) e run
  · exact finish_grant entry e tail

end Discv5.CandidateFind.ARM64
