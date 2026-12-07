import Proofs.Discv5EntrySetARM64Bytes

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (Within writeBytes_outside)
open Discv5.Bucket.ARM64 (offset_in read64_write64 read64_write64_disjoint wordBytes write64_bytes)

set_option maxRecDepth 14000
set_option maxHeartbeats 700000

private theorem count_valid {s : State} (entry : Entry s) : (Region.mk (countAddress s) 8).Valid := by
  have valid := entry.readValid (table s) (by simp [readRegions])
  change (countAddress s).toNat + (8 + capacity*slotSize) ≤ 2^64 at valid
  change (countAddress s).toNat + 8 ≤ 2^64
  omega

private theorem count_separate {s : State} (entry : Entry s) {i : Nat} (fit : i < capacity) :
    (Region.mk (countAddress s) 8).Disjoint (slotRegion s i 0 slotSize) := by
  intro a first second
  have before : a.toNat < (countAddress s).toNat + 8 := first.2
  have after : (slotRegion s i 0 slotSize).base.toNat ≤ a.toNat := second.1
  rw [slot_nat entry fit (by decide)] at after
  change (countAddress s).toNat + 8 + slotSize * i + 0 ≤ a.toNat at after
  omega

private theorem count_away {s : State} (entry : Entry s) {i off n : Nat} (fit : i < capacity)
    (fits : off + n ≤ slotSize) (j : Nat) (hj : j < 8) :
    ¬ Within (slotAddress s i + BitVec.ofNat 64 off) n (countAddress s + BitVec.ofNat 64 j) := by
  rintro ⟨k, hk, hit⟩
  have whole := slot_valid entry fit (off:=0) (width:=slotSize) (by decide) (by simp)
  apply count_separate entry fit _
  · exact offset_in (count_valid entry) hj
  · apply within_region _ whole
    refine ⟨off+k, by change off+k < slotSize; omega, ?_⟩
    rw [hit, slot_region_base, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem read_count_slot_patch {s : State} (entry : Entry s) (m : Memory) {i off : Nat}
    (fit : i < capacity) (bytes : List (BitVec 8)) (fits : off + bytes.length ≤ slotSize) :
    (m.writeBytes (slotAddress s i + BitVec.ofNat 64 off) bytes).read64 (countAddress s) =
      m.read64 (countAddress s) := by
  apply read64_congr
  intro j hj
  exact writeBytes_outside _ _ _ _ (count_away entry fit fits j hj)

theorem installed_count {s : State} (entry : Entry s) (m : Memory) {i : Nat} (fit : i < capacity) :
    (installMemory s i m).read64 (countAddress s) = m.read64 (countAddress s) := by
  let key := Discv5.Copy.ARM64.readBytes s.mem (keyLoan s).base (keyLength s)
  let val := Discv5.Copy.ARM64.readBytes s.mem (valueLoan s).base (valueLength s)
  let tag := (s.readReg64 .x2).truncate 8
  let len := (s.readReg64 .x4).truncate 8
  let addr := slotAddress s i
  have tagPatch : m.write8 addr tag = m.writeBytes (addr + BitVec.ofNat 64 0) [tag] := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  change ((((m.write8 addr tag).writeBytes (addr + BitVec.ofNat 64 1) [len]).writeBytes
    (addr + BitVec.ofNat 64 8) key).writeBytes (addr + BitVec.ofNat 64 24) val).read64 (countAddress s) = _
  rw [tagPatch]
  have keyFit : 8+key.length ≤ slotSize := by
    have bound := entry.keySize.2
    change keyLength s ≤ 16 at bound
    dsimp only [key]
    rw [Discv5.Copy.ARM64.readBytes_length]
    change 8+keyLength s ≤ 96
    omega
  have valFit : 24+val.length ≤ slotSize := by
    have bound := entry.valueSize
    change valueLength s ≤ 64 at bound
    dsimp only [val]
    rw [Discv5.Copy.ARM64.readBytes_length]
    change 24+valueLength s ≤ 96
    omega
  rw [read_count_slot_patch entry _ fit _ valFit, read_count_slot_patch entry _ fit _ keyFit,
    read_count_slot_patch entry _ fit _ (by change 2 ≤ 96; decide : 1 + [len].length ≤ slotSize),
    read_count_slot_patch entry _ fit _ (by change 1 ≤ 96; decide : 0 + [tag].length ≤ slotSize)]

theorem count_patch_bytes {s : State} (entry : Entry s) (m : Memory) {i off : Nat}
    (fit : i < capacity) (inside : off < slotSize) :
    oldByte s (countUpdated s m) i off = oldByte s m i off := by
  unfold countUpdated oldByte Memory.read8
  rw [write64_bytes, writeBytes_outside]
  intro hit
  apply count_separate entry fit (slotAddress s i + BitVec.ofNat 64 off)
  · exact within_region _ (count_valid entry) (by simpa using hit)
  · apply within_region _ (slot_valid entry fit (off:=0) (width:=slotSize) (by decide) (by simp))
    exact ⟨off, inside, by rw [slot_region_base, BitVec.add_zero]⟩

theorem spilled_count {s : State} (entry : Entry s) : (spilled s).read64 (countAddress s) =
    BitVec.ofNat 64 (count s) := by
  have eq : (moveArguments s).mem = spilled s := move_memory s
  rw [← eq, saved_count entry]
  unfold count
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem spilled_slot {s : State} (entry : Entry s) {i off : Nat}
    (fit : i < capacity) (inside : off < slotSize) : oldByte s (spilled s) i off = oldByte s s.mem i off := by
  unfold oldByte Memory.read8
  have owned := slot_subset entry fit (off:=0) (width:=slotSize) (by simp)
    (a := slotAddress s i + BitVec.ofNat 64 off) ⟨off, inside, by rw [slot_region_base, BitVec.add_zero]⟩
  have same := stack_prefix_outside entry (Nat.le_of_eq (Discv5.Bucket.ARM64.saved_length s 6))
    (p := slotAddress s i + BitVec.ofNat 64 off) (fun hit => entry.stackApart (table s) (by simp) _ hit owned)
  change (spilled s).cells _ = _ at same
  rw [same]

theorem shifted_bytes {s : State} (entry : Entry s) {i idx off : Nat} (room : count s < capacity)
    (idxFit : idx ≤ count s) (fit : i < capacity) (inside : off < slotSize) :
    oldByte s (countUpdated s (shiftTail s (count s) (count s-idx) (spilled s))) i off =
      if idx < i ∧ i ≤ count s then oldByte s s.mem (i-1) off else oldByte s s.mem i off := by
  rw [count_patch_bytes entry _ fit inside]
  have moved := shiftTail_slots entry (count s) (count s-idx) room (by omega) (spilled s) fit
  have boundary : count s - (count s - idx) = idx := by omega
  rw [boundary] at moved
  split
  · rename_i shifts
    rw [if_pos shifts] at moved
    exact (byte_equal inside moved).trans (spilled_slot entry (by omega) inside)
  · rename_i keeps
    rw [if_neg keeps] at moved
    exact (byte_equal inside moved).trans (spilled_slot entry fit inside)

theorem slot_read_at (s : State) (mem : Memory) (slot start size : Nat) {i : Nat} (fit : i < size) :
    (readBytes mem (slotAddress s slot + BitVec.ofNat 64 start) size)[i]'(by rw [readBytes_length]; exact fit) =
      oldByte s mem slot (start+i) := by
  apply UInt8.toBitVec_inj.mp
  rw [read_at _ _ _ _ fit, BitVec.add_assoc, ← BitVec.ofNat_add]
  simp [oldByte]

theorem input_valid {s : State} (entry : Entry s) : (input s).Valid := by
  obtain ⟨nonzero, keyFits⟩ := entry.keySize
  have valueFits := entry.valueSize
  unfold Discv5.EntrySet.Entry.Valid input
  simp only [readBytes_length]
  exact ⟨nonzero, keyFits, valueFits⟩

theorem slot_matches {s : State} {mem : Memory} {i : Nat} {wanted : Discv5.EntrySet.Entry}
    (valid : wanted.Valid)
    (keyTag : oldByte s mem i 0 = UInt8.ofNat wanted.key.length)
    (valTag : oldByte s mem i 1 = UInt8.ofNat wanted.value.length)
    (keys : ∀ j (fits : j < wanted.key.length), oldByte s mem i (keyOffset+j) = wanted.key[j])
    (values : ∀ j (fits : j < wanted.value.length), oldByte s mem i (valueOffset+j) = wanted.value[j]) :
    readSlot s mem i = wanted := by
  obtain ⟨_, keyFits, valFits⟩ := valid
  have kk : wanted.key.length < 256 := by change wanted.key.length ≤ 16 at keyFits; omega
  have vv : wanted.value.length < 256 := by change wanted.value.length ≤ 64 at valFits; omega
  have kLen : (oldByte s mem i 0).toNat = wanted.key.length := by
    rw [keyTag]
    change wanted.key.length % 256 = wanted.key.length
    exact Nat.mod_eq_of_lt kk
  have vLen : (oldByte s mem i 1).toNat = wanted.value.length := by
    rw [valTag]
    change wanted.value.length % 256 = wanted.value.length
    exact Nat.mod_eq_of_lt vv
  unfold readSlot
  rw [kLen, vLen]
  congr 1
  · apply List.ext_getElem (readBytes_length _ _ _)
    intro j _ hj
    rw [slot_read_at _ _ _ _ _ hj]
    exact keys j hj
  · apply List.ext_getElem (readBytes_length _ _ _)
    intro j _ hj
    rw [slot_read_at _ _ _ _ _ hj]
    exact values j hj

theorem slot_old {s : State} (entry : Entry s) {mem : Memory} {i j : Nat} (used : j < count s)
    (same : ∀ off < slotSize, oldByte s mem i off = oldByte s s.mem j off) :
    readSlot s mem i = readSlot s s.mem j := by
  have source := entries_at s s.mem (count s) j used
  have valid := entry.slotsValid _ (source ▸ List.getElem_mem (by change j < (entries s s.mem (count s)).length; rwa [entries_count]))
  have keyFit := valid.2.1
  have valFit := valid.2.2
  apply slot_matches valid
  · rw [same 0 (by decide)]
    change oldByte s s.mem j 0 = UInt8.ofNat (readSlot s s.mem j).key.length
    unfold readSlot
    rw [readBytes_length]
    exact Eq.symm UInt8.ofNat_toNat
  · rw [same 1 (by decide)]
    change oldByte s s.mem j 1 = UInt8.ofNat (readSlot s s.mem j).value.length
    unfold readSlot
    rw [readBytes_length]
    exact Eq.symm UInt8.ofNat_toNat
  · intro k hk
    have fits : keyOffset+k < slotSize := by
      change keyOffset+k < 96
      change 8+k < 96
      change (readSlot s s.mem j).key.length ≤ 16 at keyFit
      omega
    rw [same _ fits]
    have tagFit : k < (oldByte s s.mem j 0).toNat := by
      simpa only [readSlot, readBytes_length] using hk
    exact (slot_read_at s s.mem j keyOffset _ tagFit).symm
  · intro k hk
    have fits : valueOffset+k < slotSize := by
      change 24+k < 96
      change (readSlot s s.mem j).value.length ≤ 64 at valFit
      omega
    rw [same _ fits]
    have tagFit : k < (oldByte s s.mem j 1).toNat := by
      simpa only [readSlot, readBytes_length] using hk
    exact (slot_read_at s s.mem j valueOffset _ tagFit).symm

theorem slot_installed {s : State} (entry : Entry s) {mem : Memory} {i : Nat}
    (same : ∀ off < slotSize, oldByte s mem i off = overwriteByte (input s) (oldByte s s.mem i) off) :
    readSlot s mem i = input s := by
  have valid := input_valid entry
  have keyFit := valid.2.1
  have valFit := valid.2.2
  apply slot_matches valid
  · rw [same 0 (by decide)]
    simp [overwriteByte]
  · rw [same 1 (by decide)]
    simp [overwriteByte]
  · intro k hk
    have fits : keyOffset+k < slotSize := by change 8+k < 96; change (input s).key.length ≤ 16 at keyFit; omega
    rw [same _ fits]
    have key : keyOffset ≤ keyOffset+k ∧ keyOffset+k < keyOffset + (input s).key.length := by omega
    have lower : keyOffset+k ≠ 0 := by change 8+k ≠ 0; omega
    have lower' : keyOffset+k ≠ 1 := by change 8+k ≠ 1; omega
    simp only [overwriteByte, if_neg lower, if_neg lower', if_pos key, Nat.add_sub_cancel_left]
    exact getElem!_pos (input s).key k hk
  · intro k hk
    have fits : valueOffset+k < slotSize := by change 24+k < 96; change (input s).value.length ≤ 64 at valFit; omega
    rw [same _ fits]
    have value : valueOffset ≤ valueOffset+k ∧ valueOffset+k < valueOffset + (input s).value.length := by omega
    have key : ¬ (keyOffset ≤ valueOffset+k ∧ valueOffset+k < keyOffset + (input s).key.length) := by
      change ¬ (8 ≤ 24+k ∧ 24+k < 8+(input s).key.length)
      change (input s).key.length ≤ 16 at keyFit
      omega
    have lower : valueOffset+k ≠ 0 := by change 24+k ≠ 0; omega
    have lower' : valueOffset+k ≠ 1 := by change 24+k ≠ 1; omega
    simp only [overwriteByte, if_neg lower, if_neg lower', if_neg key, if_pos value, Nat.add_sub_cancel_left]
    exact getElem!_pos (input s).value k hk

end Discv5.EntrySet.ARM64
