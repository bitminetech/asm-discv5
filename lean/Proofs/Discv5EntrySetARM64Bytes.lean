import Proofs.Discv5EntrySetARM64Run

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (Within writeBytes_outside read_written)
open Discv5.Bucket.ARM64 (offset_in read64_write64 read64_write64_disjoint write64_bytes)

set_option maxRecDepth 11000
set_option maxHeartbeats 3000000

private theorem offset_next (base : Address) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i+1) := by
  rw [BitVec.add_assoc, Nat.add_comm i 1]
  change base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add]

theorem native_octet (m : Memory) (base : Address) (n i : Nat) (fit : i < n) :
    (Discv5.Copy.ARM64.readBytes m base n)[i]! = m.read8 (base + BitVec.ofNat 64 i) := by
  induction n generalizing i base with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.ARM64.readBytes]
    | succ i =>
      change (Discv5.Copy.ARM64.readBytes m (base + 1#64) n)[i]! = _
      rw [ih _ _ (by omega), offset_next]

theorem byte_equal {s : State} {m n : Memory} {i j off : Nat} (fits : off < slotSize)
    (same : slotBytes s m i = slotBytes s n j) :
    oldByte s m i off = oldByte s n j off := by
  have eq := congrArg (fun cells : List (BitVec 8) => cells[off]!) same
  dsimp only [slotBytes] at eq
  rw [native_octet _ _ _ _ fits, native_octet _ _ _ _ fits, slot_region_base, slot_region_base, BitVec.add_zero, BitVec.add_zero] at eq
  exact congrArg (fun b : BitVec 8 => UInt8.ofNat b.toNat) eq

theorem offset_inj {base : Address} {i j : Nat} (fi : i < 2^64) (fj : j < 2^64)
    (eq : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have same := (BitVec.add_right_inj base).mp eq
  have values := congrArg BitVec.toNat same
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fi, Nat.mod_eq_of_lt fj] using values

theorem patch_octet (m : Memory) (base : Address) (start : Nat) (data : List (BitVec 8))
    (fits : start + data.length ≤ 2^64) (i : Nat) (finite : i < 2^64) :
    (m.writeBytes (base + BitVec.ofNat 64 start) data).read8 (base + BitVec.ofNat 64 i) =
      if start ≤ i ∧ i < start + data.length then data[i-start]!
      else m.read8 (base + BitVec.ofNat 64 i) := by
  by_cases hit : start ≤ i ∧ i < start + data.length
  · rw [if_pos hit]
    have index : i - start < data.length := by omega
    have address : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 start + BitVec.ofNat 64 (i-start) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show start + (i-start) = i by omega]
    rw [address, ← native_octet _ _ _ _ index, read_written _ _ _ (by omega)]
  · rw [if_neg hit]
    unfold Memory.read8
    rw [writeBytes_outside]
    rintro ⟨j, hj, shared⟩
    apply hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at shared
    have offsets := offset_inj finite (by omega : start + j < 2^64) shared
    omega

theorem cross_slot {s : State} (entry : Entry s) (m : Memory) {i j off start : Nat}
    (readSlotFits : i < capacity) (writeSlotFits : j < capacity)
    (different : i ≠ j) (offFits : off < slotSize) (data : List (BitVec 8))
    (writeFits : start + data.length ≤ slotSize) :
    oldByte s (m.writeBytes (slotAddress s j + BitVec.ofNat 64 start) data) i off = oldByte s m i off := by
  unfold oldByte Memory.read8
  rw [writeBytes_outside]
  intro owns
  have validI := slot_valid entry readSlotFits (off:=0) (width:=slotSize) (by decide) (by simp)
  have validJ := slot_valid entry writeSlotFits (off:=0) (width:=slotSize) (by decide) (by simp)
  apply separate_slots entry readSlotFits writeSlotFits different _
  · apply within_region _ validI
    exact ⟨off, offFits, by rw [slot_region_base, BitVec.add_zero]⟩
  · apply within_region _ validJ
    obtain ⟨k, hk, same⟩ := owns
    refine ⟨start+k, by change start+k < slotSize; omega, ?_⟩
    rw [same, slot_region_base, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem install_elsewhere {s : State} (entry : Entry s) (m : Memory) {i j off : Nat}
    (readFits : i < capacity) (writeFits : j < capacity) (different : i ≠ j) (offFits : off < slotSize) :
    oldByte s (installMemory s j m) i off = oldByte s m i off := by
  let key := Discv5.Copy.ARM64.readBytes s.mem (keyLoan s).base (keyLength s)
  let val := Discv5.Copy.ARM64.readBytes s.mem (valueLoan s).base (valueLength s)
  let tag := (s.readReg64 .x2).truncate 8
  let len := (s.readReg64 .x4).truncate 8
  let base := slotAddress s j
  have tagPatch : m.write8 base tag = m.writeBytes (base + BitVec.ofNat 64 0) [tag] := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  change oldByte s ((((m.write8 base tag).writeBytes
     (base + BitVec.ofNat 64 1) [len]).writeBytes (base + BitVec.ofNat 64 8) key).writeBytes
     (base + BitVec.ofNat 64 24) val) i off = _
  rw [tagPatch]
  have keyFit : 8 + key.length ≤ slotSize := by
    have h := entry.keySize.2
    dsimp only [key]
    rw [Discv5.Copy.ARM64.readBytes_length]
    change keyLength s ≤ 16 at h
    change 8+keyLength s ≤ 96
    omega
  have valFit : 24 + val.length ≤ slotSize := by
    have h := entry.valueSize
    dsimp only [val]
    rw [Discv5.Copy.ARM64.readBytes_length]
    change valueLength s ≤ 64 at h
    change 24+valueLength s ≤ 96
    omega
  rw [cross_slot entry _ readFits writeFits different offFits _ valFit,
    cross_slot entry _ readFits writeFits different offFits _ keyFit,
    cross_slot entry _ readFits writeFits different offFits _ (by change 2 ≤ 96; decide : 1 + [len].length ≤ slotSize),
    cross_slot entry _ readFits writeFits different offFits _ (by change 1 ≤ 96; decide : 0 + [tag].length ≤ slotSize)]

private theorem key_data_index (s : State) (i : Nat) (inside : i < keyLength s) :
    UInt8.ofNat ((Discv5.Copy.ARM64.readBytes s.mem (keyLoan s).base (keyLength s))[i]!).toNat =
      (input s).key[i]! := by
  unfold input readBytes
  dsimp only [keyLoan, valueLoan]
  rw [getElem!_pos _ _ (by rwa [Discv5.Copy.ARM64.readBytes_length]),
    getElem!_pos _ _ (by rwa [List.length_map, Discv5.Copy.ARM64.readBytes_length]), List.getElem_map]

private theorem value_data_index (s : State) (i : Nat) (inside : i < valueLength s) :
    UInt8.ofNat ((Discv5.Copy.ARM64.readBytes s.mem (valueLoan s).base (valueLength s))[i]!).toNat =
      (input s).value[i]! := by
  unfold input readBytes
  dsimp only [keyLoan, valueLoan]
  rw [getElem!_pos _ _ (by rwa [Discv5.Copy.ARM64.readBytes_length]),
    getElem!_pos _ _ (by rwa [List.length_map, Discv5.Copy.ARM64.readBytes_length]), List.getElem_map]

theorem install_here {s : State} (entry : Entry s) (m : Memory) (i off : Nat) (inside : off < slotSize) :
    oldByte s (installMemory s i m) i off = overwriteByte (input s) (oldByte s m i) off := by
  let key := Discv5.Copy.ARM64.readBytes s.mem (keyLoan s).base (keyLength s)
  let val := Discv5.Copy.ARM64.readBytes s.mem (valueLoan s).base (valueLength s)
  let tag := (s.readReg64 .x2).truncate 8
  let len := (s.readReg64 .x4).truncate 8
  let base := slotAddress s i
  have tagPatch : m.write8 base tag = m.writeBytes (base + BitVec.ofNat 64 0) [tag] := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  change UInt8.ofNat (((((m.write8 base tag).writeBytes
      (base + BitVec.ofNat 64 1) [len]).writeBytes (base + BitVec.ofNat 64 8) key).writeBytes
      (base + BitVec.ofNat 64 24) val).read8 (base + BitVec.ofNat 64 off)).toNat = _
  rw [tagPatch]
  have keyCount : key.length = keyLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  have valCount : val.length = valueLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  have keyBound : keyLength s ≤ 16 := entry.keySize.2
  have valBound : valueLength s ≤ 64 := entry.valueSize
  have finite : off < 2^64 := by change off < 96 at inside; omega
  rw [patch_octet _ _ 24 val (by rw [valCount]; omega) off finite,
    patch_octet _ _ 8 key (by rw [keyCount]; omega) off finite,
    patch_octet _ _ 1 [len] (by change 2 ≤ 2^64; decide) off finite,
    patch_octet _ _ 0 [tag] (by change 1 ≤ 2^64; decide) off finite, keyCount, valCount]
  unfold overwriteByte keyOffset valueOffset
  have kLen : (input s).key.length = keyLength s := by
    unfold input readBytes
    rw [List.length_map, Discv5.Copy.ARM64.readBytes_length]
    rfl
  have vLen : (input s).value.length = valueLength s := by
    unfold input readBytes
    rw [List.length_map, Discv5.Copy.ARM64.readBytes_length]
    rfl
  rw [kLen, vLen]
  by_cases zero : off = 0
  · subst off
    simp [tag, keyLength, Nat.mod_eq_of_lt (show (s.readReg64 .x2).toNat < 256 by change keyLength s < 256; omega)]
  · by_cases one : off = 1
    · subst off
      simp [len, valueLength, Nat.mod_eq_of_lt (show (s.readReg64 .x4).toNat < 256 by change valueLength s < 256; omega)]
    · have notTag : ¬ (0 ≤ off ∧ off < 0 + [tag].length) := by simp; omega
      have notLen : ¬ (1 ≤ off ∧ off < 1 + [len].length) := by simp; omega
      rw [if_neg zero, if_neg one, if_neg notTag, if_neg notLen]
      by_cases copiedValue : 24 ≤ off ∧ off < 24+valueLength s
      · have outsideKey : ¬ (8 ≤ off ∧ off < 8+keyLength s) := by omega
        rw [if_pos copiedValue, if_neg outsideKey, if_pos copiedValue]
        exact value_data_index s _ (by omega)
      · rw [if_neg copiedValue, if_neg copiedValue]
        by_cases copiedKey : 8 ≤ off ∧ off < 8+keyLength s
        · rw [if_pos copiedKey, if_pos copiedKey]
          exact key_data_index s _ (by omega)
        · rw [if_neg copiedKey, if_neg copiedKey]
          rfl

end Discv5.EntrySet.ARM64
