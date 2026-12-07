import Proofs.Discv5EntrySetARM64Prepare
import Proofs.Discv5EntrySetARM64KeyLoop

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

theorem readBytes_length (m : Memory) (a : Address) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes, Discv5.Copy.ARM64.readBytes_length]

theorem read_at (m : Memory) (src : Address) (n i : Nat) (inside : i < n) :
    ((readBytes m src n)[i]'(by rwa [readBytes_length])).toBitVec =
      m.read8 (src + BitVec.ofNat 64 i) := by
  induction n generalizing src i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp [readBytes, Discv5.Copy.ARM64.readBytes]
    | succ i =>
      have rest := ih (src + 1#64) i (by omega)
      change ((readBytes m (src + 1#64) n)[i]'(by rw [readBytes_length]; omega)).toBitVec = _
      rw [rest, BitVec.add_assoc]
      congr 2
      rw [show i + 1 = 1 + i by omega, BitVec.ofNat_add]

theorem entries_count (s : State) (m : Memory) (n : Nat) : (entries s m n).length = n := by
  simp [entries]

theorem entries_at (s : State) (m : Memory) (n i : Nat) (inside : i < n) :
    (entries s m n)[i]'(by rwa [entries_count]) = readSlot s m i := by
  simp [entries, List.getElem_range]

structure StableTable (initial s : State) : Prop where
  tableCells : ∀ a, (table initial).Contains a → s.mem.cells a = initial.mem.cells a
  keyCells : ∀ a, (keyLoan initial).Contains a → s.mem.cells a = initial.mem.cells a

theorem read_byte_eq {s t : Memory} (a : Address) (same : t.cells a = s.cells a) :
    t.read8 a = s.read8 a := by
  unfold Memory.read8
  rw [same]

theorem key_scanned {initial s : State} (entry : Entry initial) (memory : StableTable initial s)
    (frame : DataFrame initial s.mem) {index : Nat} (slot : index < count initial) :
    ∃ keys : ScannedKeys s,
      keys.left = (readSlot initial initial.mem index).key ∧ keys.right = (input initial).key ∧
      keys.leftBase = slotAddress initial index + BitVec.ofNat 64 keyOffset ∧
      keys.rightBase = (keyLoan initial).base := by
  let old := (readSlot initial initial.mem index).key
  let new := (input initial).key
  let start := slotAddress initial index + BitVec.ofNat 64 keyOffset
  let src := (keyLoan initial).base
  have validSlot : index < capacity := Nat.lt_of_lt_of_le slot entry.countBound
  have validEntry : (readSlot initial initial.mem index).Valid := by
    apply entry.slotsValid
    rw [← entries_at initial initial.mem (count initial) index slot]
    exact List.getElem_mem _
  have oldSmall : old.length ≤ 16 := validEntry.2.1
  have newSmall : new.length ≤ 16 := by
    change (readBytes initial.mem src (keyLength initial)).length ≤ 16
    rw [readBytes_length]
    exact entry.keySize.2
  have oldCount : old.length = (oldByte initial initial.mem index 0).toNat := by
    unfold old readSlot
    exact readBytes_length _ _ _
  have newCount : new.length = keyLength initial := by
    unfold new input
    exact readBytes_length _ _ _
  have leftInside (i : Nat) (hi : i < old.length) :
      (table initial).Contains (start + BitVec.ofNat 64 i) := by
    have eq : (slotRegion initial index keyOffset old.length).base = start :=
      slot_region_base _ _ _ _
    rw [← eq]
    exact slot_subset entry validSlot (off := keyOffset) (width := old.length)
      (by change 8 + old.length ≤ 96; omega) ⟨i, hi, rfl⟩
  have rightInside (i : Nat) (hi : i < new.length) :
      (keyLoan initial).Contains (src + BitVec.ofNat 64 i) := by
    exact offset_in (entry.readValid (keyLoan initial) (by simp [readRegions])) (by
      change i < keyLength initial
      omega)
  refine ⟨⟨old, new, start, src, oldSmall, newSmall, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · intro i h
    rw [read_byte_eq _ (memory.tableCells _ (leftInside i h))]
    have fit := h
    change i < (readBytes initial.mem start (oldByte initial initial.mem index 0).toNat).length at fit
    rw [readBytes_length] at fit
    exact (read_at _ _ _ _ fit).symm
  · intro i h
    rw [read_byte_eq _ (memory.keyCells _ (rightInside i h))]
    exact (read_at initial.mem src (keyLength initial) i (by omega)).symm
  · intro i h
    have baseEq : (slotRegion initial index (keyOffset + i) 1).base = start + BitVec.ofNat 64 i := by
      rw [slot_region_base]
      change slotAddress initial index + BitVec.ofNat 64 (keyOffset + i) =
        slotAddress initial index + BitVec.ofNat 64 keyOffset + BitVec.ofNat 64 i
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [← baseEq]
    exact read_piece _ _ (slot_fits (s := initial) validSlot
      (by change 8 + i + 1 ≤ 96; omega)) (frame.reads (table initial) (by simp [readRegions]))
  · intro i h
    exact read_piece s.mem (keyLoan initial) (off := i) (width := 1) (by change i + 1 ≤ keyLength initial; omega)
      (frame.reads (keyLoan initial) (by simp [readRegions]))

end Discv5.EntrySet.ARM64
