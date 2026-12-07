import Proofs.Discv5CandidateInsertARM64Capacity
import Proofs.Discv5CopyARM64Memory

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write_bytes_preserves_read offset_in)
open Discv5.Copy.ARM64 (readBytes readBytes_length readBytes_outside read_written writeBytes_outside writeBytes_perm)
open Discv5.Zero.ARM64 (Within)

structure DataFrame (s : State) (m : Memory) : Prop where
  permissions : m.perm = s.mem.perm
  outside : ∀ p, ¬ (stack s).Contains p → ¬ (tableLoan s).Contains p → m.cells p = s.mem.cells p
  readable : ∀ a n, s.mem.canRead a n = true → m.canRead a n = true

theorem DataFrame.write {s : State} {m : Memory} (frame : DataFrame s m) {a : Address} {bytes : List (BitVec 8)}
    (inside : ∀ p, Within a bytes.length p → (tableLoan s).Contains p) :
    DataFrame s (m.writeBytes a bytes) := by
  constructor
  · funext p
    exact (writeBytes_perm m a p bytes).trans (congrArg (fun perms => perms p) frame.permissions)
  · intro p stackOutside tableOutside
    exact (writeBytes_outside m a p bytes (fun hit => tableOutside (inside p hit))).trans
      (frame.outside p stackOutside tableOutside)
  · intro p n read
    exact write_bytes_preserves_read m a p bytes n (frame.readable p n read)

theorem frame_after_find {initial source after : State} (entry : Entry initial) (ready : FindReady initial source)
    (found : FindReturned initial source after) : DataFrame initial after.mem := by
  refine ⟨?_, fun p outside _ => cells_after_find entry found outside, ?_⟩
  · rw [found.permissions, spilled]
    exact funext (fun p => writeBytes_perm _ _ p _)
  · intro p n read
    rw [found.memory]
    unfold Discv5.CandidateFind.ARM64.spilled
    have memory : (findEnter initial source).mem = spilled initial := ready.memory
    rw [memory]
    apply write_bytes_preserves_read
    unfold spilled
    exact write_bytes_preserves_read _ _ _ _ _ read

def slotBytes (s : State) (m : Memory) (index : Nat) : List (BitVec 8) :=
  readBytes m (slot s index) 112

def shiftSlot (s : State) (m : Memory) (index : Nat) : Memory :=
  m.writeBytes (slot s index) (slotBytes s m (index - 1))

theorem slot_bytes_length (s : State) (m : Memory) (index : Nat) : (slotBytes s m index).length = 112 :=
  readBytes_length m (slot s index) 112

theorem shift_frame {s : State} (entry : Entry s) {m : Memory} (frame : DataFrame s m)
    (index : Nat) (valid : index < capacity) : DataFrame s (shiftSlot s m index) := by
  apply frame.write
  intro a hit
  rw [slot_bytes_length] at hit
  obtain ⟨j, width, rfl⟩ := hit
  exact slot_in_table entry valid width

theorem shift_copies (s : State) (m : Memory) (index : Nat) :
    slotBytes s (shiftSlot s m index) index = slotBytes s m (index - 1) := by
  unfold shiftSlot
  have exactBytes := read_written m (slot s index) (slotBytes s m (index - 1))
    (by rw [slot_bytes_length]; decide)
  rw [slot_bytes_length] at exactBytes
  exact exactBytes

theorem shift_preserves {s : State} (entry : Entry s) (m : Memory) {i j : Nat}
    (left : i < capacity) (right : j < capacity) (different : i ≠ j) :
    slotBytes s (shiftSlot s m j) i = slotBytes s m i := by
  unfold slotBytes shiftSlot
  apply readBytes_outside
  intro p first second
  rw [slot_bytes_length] at second
  obtain ⟨x, hx, atFirst⟩ := first
  obtain ⟨y, hy, atSecond⟩ := second
  have inFirst := atFirst.symm ▸ offset_in (slot_valid entry left) hx
  have inSecond := atSecond.symm ▸ offset_in (slot_valid entry right) hy
  rcases Nat.lt_or_gt_of_ne different with less | greater
  · exact slots_separate entry left right less p inFirst inSecond
  · exact slots_separate entry right left greater p inSecond inFirst

def shiftTail (s : State) (last : Nat) : Nat → Memory → Memory
  | 0, m => m
  | steps + 1, m => shiftTail s (last - 1) steps (shiftSlot s m last)

theorem shiftTail_slots {s : State} (entry : Entry s) (last steps : Nat)
    (valid : last < capacity) (moves : steps ≤ last) (m : Memory) {i : Nat} (slotIndex : i < capacity) :
    slotBytes s (shiftTail s last steps m) i =
      if last - steps < i ∧ i ≤ last then slotBytes s m (i - 1) else slotBytes s m i := by
  induction steps generalizing last m i with
  | zero =>
    have impossible : ¬ (last - 0 < i ∧ i ≤ last) := by omega
    simp only [shiftTail, if_neg impossible]
  | succ steps ih =>
    unfold shiftTail
    rw [ih (last - 1) (by omega) (by omega) _ slotIndex]
    by_cases top : i = last
    · subst i
      have previous : ¬ ((last - 1) - steps < last ∧ last ≤ last - 1) := by omega
      have moved : last - (steps + 1) < last ∧ last ≤ last := by omega
      simp only [if_neg previous, if_pos moved, shift_copies]
    · by_cases range : last - (steps + 1) < i ∧ i ≤ last
      · have below : (last - 1) - steps < i ∧ i ≤ last - 1 := by omega
        simp only [if_pos range, if_pos below]
        exact shift_preserves entry m (by omega) valid (by omega)
      · have below : ¬ ((last - 1) - steps < i ∧ i ≤ last - 1) := by omega
        simp only [if_neg range, if_neg below]
        exact shift_preserves entry m slotIndex valid top

theorem shiftTail_frame {s : State} (entry : Entry s) {m : Memory} (frame : DataFrame s m)
    (last steps : Nat) (valid : last < capacity) : DataFrame s (shiftTail s last steps m) := by
  induction steps generalizing last m with
  | zero => exact frame
  | succ steps ih => exact ih (shift_frame entry frame last valid) (last - 1) (by omega)

theorem count_contains {s : State} (entry : Entry s) {p : Address}
    (hit : Within (countAddress s) 8 p) : (tableLoan s).Contains p := by
  obtain ⟨j, width, rfl⟩ := hit
  exact offset_in (table_valid entry) (show j < 1800 by omega)

theorem count_slot_separate {s : State} (entry : Entry s) {i : Nat} (valid : i < capacity) {p : Address}
    (countByte : Within (countAddress s) 8 p) (slotByte : Within (slot s i) 112 p) : False := by
  have cw : (Region.mk (countAddress s) 8).Valid := by
    have table := table_valid entry
    change (countAddress s).toNat + 1800 ≤ 2^64 at table
    change (countAddress s).toNat + 8 ≤ 2^64
    omega
  obtain ⟨j, hj, atCount⟩ := countByte
  obtain ⟨k, hk, atSlot⟩ := slotByte
  have upper := (atCount.symm ▸ offset_in cw hj : (Region.mk (countAddress s) 8).Contains p).2
  have lower := (atSlot.symm ▸ offset_in (slot_valid entry valid) hk : (Region.mk (slot s i) 112).Contains p).1
  change p.toNat < (countAddress s).toNat + 8 at upper
  change (slot s i).toNat ≤ p.toNat at lower
  rw [count_address_nat entry] at upper
  rw [slot_address_nat entry valid] at lower
  omega

theorem shiftTail_outside_slots {s : State} (last steps : Nat) (valid : last < capacity)
    (m : Memory) {p : Address} (outside : ∀ i < capacity, ¬Within (slot s i) 112 p) :
    (shiftTail s last steps m).cells p = m.cells p := by
  induction steps generalizing last m with
  | zero => rfl
  | succ steps ih =>
    unfold shiftTail
    rw [ih (last-1) (by omega)]
    apply writeBytes_outside
    rw [slot_bytes_length]
    exact outside last valid

end Discv5.CandidateInsert.ARM64
