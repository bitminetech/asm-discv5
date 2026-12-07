import Proofs.Discv5CandidateInsertARM64Grants
import Proofs.Discv5ZeroARM64Trace

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read_from_byte_grants)
open Discv5.Zero.ARM64 (Within allPerm_byte)

theorem region_offset {r : Region} {a : Address} (inside : r.Contains a) : Within r.base r.size a := by
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at inside
  refine ⟨a.toNat-r.base.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have fit := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem region_read_byte {m : Memory} {r : Region} (readable : m.canRead r.base r.size = true)
    (a : Address) (inside : r.Contains a) : m.canRead a 1 = true := by
  obtain ⟨offset, width, rfl⟩ := region_offset inside
  exact read_subspan readable (offset := offset) (width := 1) (by omega)

theorem read_loan_byte {s : State} (entry : Entry s) (a : Address) (loan : readLoan s a) : s.mem.canRead a 1 = true := by
  rcases loan with (scratchByte | localByte | nodeByte) | lookupByte | stackByte
  · exact region_read_byte entry.scratchRead a scratchByte
  · exact region_read_byte entry.localRead a localByte
  · exact region_read_byte entry.nodeRead a nodeByte
  · exact region_read_byte entry.lookupRead a lookupByte
  · obtain ⟨i, width, rfl⟩ := region_offset stackByte
    exact entry.stackRead i width

theorem write_from_bytes (m : Memory) (base : Address) (n : Nat)
    (byte : ∀ i < n, m.canWrite (base + BitVec.ofNat 64 i) 1 = true) : m.canWrite base n = true := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    have head : m.canWrite base 1 = true := by simpa using byte 0 (by omega)
    have tail : m.canWrite (base + 1#64) n = true := by
      apply ih
      intro i width
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact byte (1+i) (by omega)
    unfold Memory.canWrite
    rw [Nat.add_comm n 1]
    rw [Discv5.Zero.ARM64.allPerm_split (p := 1)]
    exact Bool.and_eq_true_iff.mpr ⟨head, tail⟩

theorem copy_grants {s : State} (entry : Entry s) (site : Site) {dst src : Address} {width : Nat}
    (readable : s.mem.canRead src width = true) (writable : s.mem.canWrite dst width = true)
    (readRegion : ∀ p, Within src width p → readLoan s p)
    (writeRegion : ∀ p, Within dst width p → writableLoan s p) :
    GrantedTrace s (copyTrace s.pc site dst src width) := by
  apply GrantedTrace.cons (grant_event entry site)
  intro e member
  obtain ⟨step, seen, rfl⟩ := List.mem_map.mp member
  obtain ⟨atCode, reads, writes⟩ := Discv5.Copy.ARM64.callFacts seen
  have canExec : s.mem.canExec step.pc 4 = true := by
    obtain ⟨i, pc, _⟩ := atCode
    rw [pc]
    exact (entry.copyImage i).2.1
  refine ⟨canExec, ?_, ?_, ?_⟩
  · intro i width
    obtain ⟨off, bound, same⟩ := atCode.code_byte width
    exact ⟨copyCode s.pc, copy_in_code s.pc, same.symm ▸ offset_in (entry.codeValid _ (copy_in_code s.pc)) bound⟩
  · intro a n reading
    have location : ∀ j < n, Within src width (a + BitVec.ofNat 64 j) := reads a n reading
    refine ⟨read_from_byte_grants _ _ _ ?_, fun j inside => readRegion _ (location j inside)⟩
    intro j inside
    obtain ⟨off, bound, same⟩ := location j inside
    rw [same]
    exact read_subspan readable (offset := off) (width := 1) (by omega)
  · intro a n writing
    have location : ∀ j < n, Within dst width (a + BitVec.ofNat 64 j) := writes a n writing
    refine ⟨write_from_bytes _ _ _ ?_, fun j inside => writeRegion _ (location j inside)⟩
    intro j inside
    obtain ⟨off, bound, same⟩ := location j inside
    rw [same]
    exact allPerm_byte writable bound

theorem frame_read_grants {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5) :
    GrantedTrace s (restoreTrace s n) := by
  induction n with
  | zero => simp [restoreTrace, GrantedTrace]
  | succ n ih =>
    apply (ih (by omega)).append
    intro e member
    rcases List.mem_singleton.mp member with rfl
    unfold restoreEvent Discv5.Bucket.ARM64.slot
    exact grant_frame_read entry (restoreSite n) (off := 8*(2*(5-n))) (width := 16) (by omega)

theorem epilogue_grants {s : State} (entry : Entry s) : GrantedTrace s (epilogue s) := by
  have head := frame_read_grants entry 5 (by decide)
  have top : Granted s (event s.pc 71 (some ((frame s).base, 16))) := by
    have allowed := grant_frame_read entry 71 (off := 0) (width := 16) (by decide)
    simpa using allowed
  exact head.append (.cons top (.cons (grant_event entry 72) (by simp [GrantedTrace])))

private theorem count_read_grant {s : State} (entry : Entry s) (site : Site) :
    Granted s (event s.pc site (some (countAddress s, 8))) := by
  apply grant_read entry site
  · exact read_subspan entry.lookupRead (offset := 48) (width := 8) (by change 56 ≤ 1848; decide)
  · intro i hi
    exact Or.inr (Or.inl (table_in_lookup entry (count_contains entry ⟨i, hi, rfl⟩)))

theorem order_setup_grants {s : State} (entry : Entry s) : GrantedTrace s (startOrderTrace s) :=
  .cons (grant_event entry 19) (.cons (count_read_grant entry 20) (.cons (grant_event entry 21) (by simp [GrantedTrace])))

private theorem check_shift_grants {s : State} (entry : Entry s) : GrantedTrace s (shiftCheck s.pc) :=
  .cons (grant_event entry 38) (.cons (grant_event entry 39) (by simp [GrantedTrace]))

private theorem move_slot_grants {s : State} (entry : Entry s) {i : Nat} (inside : i < capacity) :
    GrantedTrace s (moveSlotTrace s i) := by
  have earlier : i-1 < capacity := by omega
  have setup : GrantedTrace s (shiftArguments s.pc) := by
    intro e seen
    simp only [shiftArguments, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact grant_event entry _
  have copy : GrantedTrace s (copyTrace s.pc 46 (slot s i) (slot s (i-1)) 112) := by
    apply copy_grants entry 46 (slot_read entry earlier) (slot_write entry inside (by decide))
    · rintro _ ⟨j, width, rfl⟩
      exact Or.inr (Or.inl (slot_in_lookup entry earlier width))
    · exact fun _ seen => Or.inr (slot_contains entry inside (by decide : 112 ≤ 112) seen)
  exact (setup.append copy).append (.cons (grant_event entry 47) (by simp [GrantedTrace]))

private theorem shift_trace_grants {s : State} (entry : Entry s) (last steps : Nat) (inside : last < capacity) :
    GrantedTrace s (shiftTrace s last steps) := by
  induction steps generalizing last with
  | zero => exact check_shift_grants entry
  | succ steps ih =>
    exact ((check_shift_grants entry).append (move_slot_grants entry inside)).append (ih (last-1) (by omega))

private theorem place_grants {s : State} (entry : Entry s) {index : Nat} (inside : index < capacity) :
    GrantedTrace s (placeTrace s index) := by
  have setup : GrantedTrace s (placeArguments s.pc) := by
    intro e seen
    simp only [placeArguments, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact grant_event entry _
  apply setup.append
  apply copy_grants entry 54 entry.nodeRead (slot_write entry inside (by decide))
  · rintro _ ⟨i, width, rfl⟩
    exact Or.inl (Or.inr (Or.inr (offset_in entry.nodeValid width)))
  · exact fun _ seen => Or.inr (slot_contains entry inside (by decide : 104 ≤ 112) seen)

private theorem clear_grants {s : State} (entry : Entry s) {index : Nat} (inside : index < capacity) :
    GrantedTrace s (clearTrace s index) := by
  apply GrantedTrace.cons (grant_event entry 55)
  intro e seen
  rcases List.mem_singleton.mp seen with rfl
  apply grant_write entry 56
  · exact perm_subspan (slot_write entry inside (by decide : 112 ≤ 112)) (offset := 104) (by decide)
  · intro i hi
    exact Or.inr (slot_contains entry inside (by decide) (status_in_slot s index ⟨i, hi, rfl⟩))

private theorem count_update_grants {s : State} (entry : Entry s) : GrantedTrace s (countUpdateTrace s) := by
  intro e seen
  simp only [countUpdateTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_read_grant entry 57
  · exact grant_event entry 58
  · exact grant_event entry 59
  · exact grant_event entry 60
  · exact grant_event entry 61
  · apply grant_write entry 62
    · have grant := perm_subspan entry.tableWrite (offset := 0) (width := 8) (by change 8 ≤ 1800; decide)
      simpa only [tableLoan, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
    · exact fun i hi => Or.inr (count_contains entry ⟨i, hi, rfl⟩)
  · exact grant_event entry 63
  · exact grant_event entry 64

theorem installation_grants {s : State} (entry : Entry s) {index : Nat} (inside : index < capacity) :
    GrantedTrace s (installTrace s index) := by
  have setup : GrantedTrace s (startShiftTrace s) := by
    intro e seen
    unfold startShiftTrace at seen
    rcases List.mem_append.mp seen with head | tail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl <;> exact grant_event entry _
    · split at tail
      · contradiction
      · rcases List.mem_singleton.mp tail with rfl
        exact grant_event entry 37
  exact ((((setup.append (shift_trace_grants entry _ _ (shiftTop_bounded s))).append
    (place_grants entry inside)).append (clear_grants entry inside)).append (count_update_grants entry)).append
    (epilogue_grants entry)

theorem rejection_grants {s : State} (entry : Entry s) : GrantedTrace s (rejectionTrace s) :=
  .cons (grant_event entry 65) (epilogue_grants entry)

end Discv5.CandidateInsert.ARM64
