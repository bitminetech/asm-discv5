import Reference.Discv5SessionPut

namespace Discv5.SessionPut
open Discv5.SessionFind

theorem search_bound (slots : Nat → Slot) (identifier endpoint : Nat → BitVec 8)
    (remaining start index : Nat)
    (h : search slots identifier endpoint start remaining = some index) :
    start ≤ index ∧ index < start + remaining := by
  induction remaining generalizing start with
  | zero => simp [search] at h
  | succ n ih =>
    simp only [search] at h
    split at h
    · cases h
      omega
    · have q := ih (start + 1) h
      omega

theorem choice_bound (slots : Nat → Slot) (remaining start oldest limit : Nat)
    (hspan : start + remaining ≤ limit) (hold : oldest < limit) :
    chooseFreeOrOldest slots remaining start oldest < limit := by
  induction remaining generalizing start oldest with
  | zero => simpa [chooseFreeOrOldest] using hold
  | succ n ih =>
    simp only [chooseFreeOrOldest]
    split
    · omega
    · apply ih
      · omega
      · split <;> omega

theorem selected_bound (slots : Nat → Slot) (identifier endpoint : Nat → BitVec 8) :
    selected slots identifier endpoint < slotCount := by
  unfold selected
  cases h : reference slots identifier endpoint with
  | none =>
    apply choice_bound <;> simp [slotCount]
  | some index =>
    have hs : search slots identifier endpoint 0 slotCount = some index := h
    have b := search_bound slots identifier endpoint slotCount 0 index hs
    simpa using b.2

theorem saturated_marker_toNat (x : BitVec 64) : (saturatedMarker x).toNat = min (x.toNat + 1) (2^64-1) := by
  unfold saturatedMarker
  split
  · rename_i h
    have hx : x = 0xffffffffffffffff#64 := by simpa using h
    subst x
    decide
  · rename_i h
    have hx : x ≠ 0xffffffffffffffff#64 := by simpa using h
    have n : x.toNat < 2^64 := x.isLt
    have ne : x.toNat ≠ 2^64-1 := by
      intro e
      apply hx
      apply BitVec.eq_of_toNat_eq
      simpa using e
    have bound : x.toNat + 1 < 2^64 := by omega
    rw [BitVec.toNat_add_of_lt (by simpa using bound)]
    simp only [Nat.min_eq_left (show x.toNat + 1 ≤ 2^64-1 by omega)]
    rfl
theorem saturated_marker_nonzero (x : BitVec 64) : saturatedMarker x ≠ 0 := by
  intro h
  have v := congrArg BitVec.toNat h
  rw [saturated_marker_toNat] at v
  change min (x.toNat + 1) (2^64-1) = 0 at v
  simp only [Nat.min_def] at v
  split at v <;> omega

theorem saturated_marker_monotone (a b : BitVec 64) (order : a ≤ b) :
    saturatedMarker a ≤ saturatedMarker b := by
  rw [BitVec.le_def] at order ⊢
  rw [saturated_marker_toNat, saturated_marker_toNat]
  simp only [Nat.min_def]
  split <;> split <;> omega

/-- Only the last two clock values share the saturated maximum marker. -/
theorem saturated_marker_max_iff (x : BitVec 64) :
    saturatedMarker x = 0xffffffffffffffff#64 ↔
      x = 0xfffffffffffffffe#64 ∨ x = 0xffffffffffffffff#64 := by
  have bound := x.isLt
  have values : (saturatedMarker x).toNat = min (x.toNat + 1) (2^64-1) :=
    saturated_marker_toNat x
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    rw [values] at eq
    simp only [BitVec.toNat_ofNat] at eq
    have cases : x.toNat = 2^64-2 ∨ x.toNat = 2^64-1 := by
      simp only [Nat.min_def] at eq
      split at eq <;> omega
    rcases cases with a | b
    · left; apply BitVec.eq_of_toNat_eq; simpa using a
    · right; apply BitVec.eq_of_toNat_eq; simpa using b
  · rintro (rfl | rfl) <;> decide


theorem first_free (slots : Nat → Slot) (offset start oldest remaining : Nat)
    (room : offset < remaining)
    (prior : ∀ j < offset, (slots (start + j)).marker ≠ 0)
    (free : (slots (start + offset)).marker = 0) :
    chooseFreeOrOldest slots remaining start oldest = start + offset := by
  induction offset generalizing start oldest remaining with
  | zero =>
    cases remaining with
    | zero => omega
    | succ n =>
      have hf : (slots start).marker = 0 := by simpa using free
      simp [chooseFreeOrOldest, hf]
  | succ off ih =>
    cases remaining with
    | zero => omega
    | succ n =>
      have occupied : (slots start).marker ≠ 0 := by simpa using prior 0 (by omega)
      simp only [chooseFreeOrOldest, beq_iff_eq, occupied, ↓reduceIte]
      have before : ∀ j < off, (slots (start + 1 + j)).marker ≠ 0 := by
        intro j hj
        have h := prior (j+1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      have hf : (slots (start + 1 + off)).marker = 0 := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using free
      have hr : off < n := by omega
      have result := ih (start+1) (if (slots start).marker.toNat < (slots oldest).marker.toNat then start else oldest) n hr before hf
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result


theorem choice_le_oldest (slots : Nat → Slot) (remaining start oldest : Nat)
    (occupied : ∀ j < remaining, (slots (start+j)).marker ≠ 0) :
    (slots (chooseFreeOrOldest slots remaining start oldest)).marker.toNat ≤
      (slots oldest).marker.toNat := by
  induction remaining generalizing start oldest with
  | zero => simp [chooseFreeOrOldest]
  | succ n ih =>
    have live : (slots start).marker ≠ 0 := by simpa using occupied 0 (by omega)
    have tail : ∀ j < n, (slots (start+1+j)).marker ≠ 0 := by
      intro j hj
      have h := occupied (j+1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    simp only [chooseFreeOrOldest, beq_iff_eq, live, ↓reduceIte]
    split
    · rename_i less
      exact Nat.le_trans (ih (start+1) start tail) (Nat.le_of_lt less)
    · rename_i greater
      exact ih (start+1) oldest tail


theorem choice_min_visited (slots : Nat → Slot) (remaining start oldest j : Nat)
    (occupied : ∀ k < remaining, (slots (start+k)).marker ≠ 0)
    (inside : j < remaining) :
    (slots (chooseFreeOrOldest slots remaining start oldest)).marker.toNat ≤
      (slots (start+j)).marker.toNat := by
  induction remaining generalizing start oldest j with
  | zero => omega
  | succ n ih =>
    have live : (slots start).marker ≠ 0 := by simpa using occupied 0 (by omega)
    have tail : ∀ k < n, (slots (start+1+k)).marker ≠ 0 := by
      intro k hk
      have h := occupied (k+1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    simp only [chooseFreeOrOldest, beq_iff_eq, live, ↓reduceIte]
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      split
      · exact choice_le_oldest slots n (start+1) start tail
      · rename_i greater
        exact Nat.le_trans (choice_le_oldest slots n (start+1) oldest tail) (Nat.le_of_not_gt greater)
    | succ j =>
      have within : j < n := by omega
      have h := ih (start+1) (if (slots start).marker.toNat < (slots oldest).marker.toNat then start else oldest) j tail within
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem selected_existing (slots : Nat → Slot) (identifier endpoint : Nat → BitVec 8)
    (index : Nat) (found : reference slots identifier endpoint = some index) :
    selected slots identifier endpoint = index := by
  simp [selected, found]

theorem selected_first_free (slots : Nat → Slot) (identifier endpoint : Nat → BitVec 8)
    (index : Nat) (missing : reference slots identifier endpoint = none)
    (inside : index < slotCount) (prior : ∀ j < index, (slots j).marker ≠ 0)
    (free : (slots index).marker = 0) : selected slots identifier endpoint = index := by
  simp only [selected, missing]
  have before : ∀ j < index, (slots (0+j)).marker ≠ 0 := by simpa using prior
  have available : (slots (0+index)).marker = 0 := by simpa using free
  simpa using first_free slots index 0 0 slotCount inside before available

theorem commit_outside (before : Nat → BitVec 8) (slotBase address : Nat)
    (value : Payload) (outside : address < slotBase ∨ slotBase + slotSize ≤ address) :
    commit before slotBase value address = before address := by
  unfold commit
  split
  · omega
  · rfl

theorem commit_inside (before : Nat → BitVec 8) (slotBase offset : Nat)
    (value : Payload) (inside : offset < slotSize) :
    commit before slotBase value (slotBase + offset) = payloadByte value offset := by
  unfold commit
  simp [show slotBase ≤ slotBase + offset ∧ slotBase + offset < slotBase + slotSize by omega]


theorem inserted_non_key_bytes_independent
    (identifier endpoint wk rk wk2 rk2 : Nat → BitVec 8) (now : BitVec 64)
    (offset : Nat) (nonkey : offset < 72 ∨ 104 ≤ offset) :
    payloadByte (inserted identifier endpoint wk rk now) offset =
      payloadByte (inserted identifier endpoint wk2 rk2 now) offset := by
  rcases nonkey with before | after
  · by_cases h32 : offset < 32 <;> by_cases h64 : offset < 64 <;> simp [payloadByte, inserted, h32, h64, before]
  · have h32 : ¬offset < 32 := by omega
    have h64 : ¬offset < 64 := by omega
    have h72 : ¬offset < 72 := by omega
    have h88 : ¬offset < 88 := by omega
    have h104 : ¬offset < 104 := by omega
    simp [payloadByte, inserted, h32, h64, h72, h88, h104]

end Discv5.SessionPut
