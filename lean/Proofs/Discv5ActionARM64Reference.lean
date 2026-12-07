import Proofs.Discv5ActionARM64Run

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed savedBytes saved_length read64_same read64_write64 write64_outside
  write64_bytes wordBytes offset_in)
open Discv5.Copy.ARM64 (readBytes read_written writeBytes_outside)
open Discv5.Zero.ARM64 (Within fill_outside fill_zero)

private theorem zero_address (a : Address) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _

private theorem readBytes_length (m : Memory) (a : Address) (n : Nat) : (readBytes m a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [readBytes, List.length_cons, ih]

private theorem read_at (m : Memory) (a : Address) (n i : Nat) (within : i < n) :
    (readBytes m a n)[i]'(by rwa [readBytes_length]) = m.read8 (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [zero_address]
      rfl
    | succ i =>
      change (readBytes m (a + 1#64) n)[i]'(by rw [readBytes_length]; omega) = m.read8 (a + BitVec.ofNat 64 (i + 1))
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        Nat.add_comm 1 i]

private theorem word_octet (x : BitVec 64) (i : Nat) (fit : i < 8) :
    (wordBytes x)[i]'(by exact fit) = littleByte x i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

private theorem write64_byte (m : Memory) (a : Address) (x : BitVec 64) (i : Nat) (fit : i < 8) :
    (m.write64 a x).read8 (a + BitVec.ofNat 64 i) = littleByte x i := by
  rw [write64_bytes]
  rw [← read_at _ _ 8 i fit]
  have bytes := read_written m a (wordBytes x) (by change 8 ≤ 2^64; decide)
  have contents : readBytes (m.writeBytes a (wordBytes x)) a 8 = wordBytes x := bytes
  have same := congrArg (fun xs : List (BitVec 8) => xs[i]?) contents
  dsimp only at same
  rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by exact fit)] at same
  exact (Option.some.inj same).trans (word_octet x i fit)

private theorem same_offset {a : Address} {i j : Nat} (fitI : i < 2^64) (fitJ : j < 2^64)
    (same : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j) : i = j := by
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp same)
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitI, Nat.mod_eq_of_lt fitJ] using eq

private theorem after_byte (base : Address) (first later : Nat) :
    base + BitVec.ofNat 64 first + BitVec.ofNat 64 later = base + BitVec.ofNat 64 (first + later) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem record_bytes (s : State) (i : Nat) (within : i < size s) :
    (recordMemory s).read8 (output s + BitVec.ofNat 64 i) = (⟨bufferHeader + used s, size s, used s + size s, kind s⟩ : Reservation).byte i := by
  unfold Reservation.byte recordMemory
  have sizeFit := (s.readReg64 .x2).isLt
  change size s < 2^64 at sizeFit
  have sizeValue : BitVec.ofNat 64 (size s) = s.readReg64 .x2 := by simp [size]
  by_cases h : i < 8
  · rw [if_pos h, sizeValue]
    have apart : ¬ Within (output s + 8#64) 8 (output s + BitVec.ofNat 64 i) := by
      rintro ⟨j, byte, hit⟩
      rw [show 8#64 = BitVec.ofNat 64 8 from rfl, after_byte] at hit
      have := same_offset (by omega) (by omega) hit
      omega
    unfold Memory.read8
    rw [write64_outside _ _ _ _ apart]
    exact write64_byte _ _ _ _ h
  · rw [if_neg h]
    by_cases mid : i < actionHeader
    · rw [if_pos mid]
      have position : output s + BitVec.ofNat 64 i = output s + 8#64 + BitVec.ofNat 64 (i - 8) := by
        rw [show 8#64 = BitVec.ofNat 64 8 from rfl, after_byte, show 8 + (i - 8) = i by omega]
      rw [position]
      exact write64_byte _ _ _ _ (by unfold actionHeader at mid; omega)
    · rw [if_neg mid]
      have lower : 16 ≤ i := Nat.le_of_not_gt mid
      have away₀ : ¬ Within (output s) 8 (output s + BitVec.ofNat 64 i) := by
        rintro ⟨j, byte, hit⟩
        have := same_offset (by omega) (by omega) hit
        omega
      have away₁ : ¬ Within (output s + 8#64) 8 (output s + BitVec.ofNat 64 i) := by
        rintro ⟨j, byte, hit⟩
        rw [show 8#64 = BitVec.ofNat 64 8 from rfl, after_byte] at hit
        have := same_offset (by omega) (by omega) hit
        omega
      unfold Memory.read8
      rw [write64_outside _ _ _ _ away₁, write64_outside _ _ _ _ away₀]
      exact fill_zero _ _ _ ⟨i, within, rfl⟩

theorem no_stack_write {actual : Nat} {s : State} (entry : Entry actual s) (a : Address)
    (outside : ¬ (frame s).Contains a) : (pushed s 6).mem.cells a = s.mem.cells a := by
  change (s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (savedBytes s 6)).cells a = _
  apply writeBytes_outside
  rintro ⟨i, fit, rfl⟩
  rw [saved_length] at fit
  exact outside (offset_in (stack_ok entry) fit)

private theorem count_region {actual : Nat} {s : State} (entry : Entry actual s) :
    (Region.mk (countField s) 8).Valid := by
  have valid := borrow_valid entry
  have bounds := entry.usedFits
  change (buffer s).toNat + capacity s ≤ 2 ^ 64 at valid
  rw [← entry.sizeHeader] at bounds
  change 24 + used s ≤ capacity s at bounds
  change (buffer s + 16#64).toNat + 8 ≤ 2 ^ 64
  rw [BitVec.toNat_add]
  change ((buffer s).toNat + 16) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem no_action_write {actual : Nat} {s : State} (entry : Entry actual s) (fit : size s ≤ available s)
    (a : Address) (frameAway : ¬ (frame s).Contains a) (publishedAway : ¬ WrittenByAppend s a) :
    (recordMemory s).cells a = s.mem.cells a := by
  have outputAway : ¬ Within (output s) (size s) a := by
    rintro ⟨i, byte, rfl⟩
    exact publishedAway (.inr (offset_in (output_valid entry fit) byte))
  have low : ¬ Within (output s) 8 a := by
    rintro ⟨i, byte, rfl⟩
    have enough := entry.requestFitsHeader
    unfold actionHeader at enough
    exact outputAway ⟨i, by omega, rfl⟩
  have high : ¬ Within (output s + 8#64) 8 a := by
    rintro ⟨i, byte, rfl⟩
    have enough := entry.requestFitsHeader
    unfold actionHeader at enough
    exact outputAway ⟨8 + i, by omega, after_byte (output s) 8 i⟩
  have countAway : ¬ Within (countField s) 8 a := by
    rintro ⟨i, byte, rfl⟩
    exact publishedAway (.inl (offset_in (count_region entry) byte))
  unfold recordMemory cleared counted
  rw [write64_outside _ _ _ _ high, write64_outside _ _ _ _ low, fill_outside _ _ _ outputAway,
    write64_outside _ _ _ _ countAway]
  exact no_stack_write entry _ frameAway

theorem record_count {actual : Nat} {s : State} (entry : Entry actual s) (fit : size s ≤ available s) :
    (recordMemory s).read64 (countField s) = BitVec.ofNat 64 (used s + size s) := by
  have away (i : Nat) (byte : i < 8) : ¬ Within (output s) (size s) (countField s + BitVec.ofNat 64 i) := by
    rintro ⟨j, data, same⟩
    have fitCount : 16 + i < 2^64 := by omega
    have fitData := capacity_success entry fit
    have capacityBound := (s.mem.read64 (buffer s)).isLt
    change capacity s < 2^64 at capacityBound
    unfold countField output at same
    rw [show 16#64 = BitVec.ofNat 64 16 from rfl, after_byte, after_byte] at same
    have offsets := same_offset fitCount (by omega) same
    unfold bufferHeader at offsets
    omega
  have stable : (recordMemory s).read64 (countField s) = (counted s).read64 (countField s) := by
    apply read64_same
    intro i inside
    unfold recordMemory cleared
    rw [write64_outside, write64_outside, fill_outside _ _ _ (away i inside)]
    · rintro ⟨j, byte, same⟩
      have header := entry.requestFitsHeader
      unfold actionHeader at header
      exact away i inside ⟨j, by omega, same⟩
    · rintro ⟨j, byte, same⟩
      have header := entry.requestFitsHeader
      unfold actionHeader at header
      rw [show 8#64 = BitVec.ofNat 64 8 from rfl, after_byte] at same
      exact away i inside ⟨8 + j, by omega, same⟩
  rw [stable, counted, read64_write64]

theorem specified_result {actual : Nat} {s t : State} (entry : Entry actual s)
    (value : t.readReg64 .x0 = returnValue s) (memory : t.mem = finalMemory s) : Result s t := by
  unfold Result
  by_cases fits : size s ≤ available s
  · rw [reference_fits fits]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [returnValue, if_pos fits] using value
    · rw [memory, finalMemory, if_pos fits]
      exact record_count entry fits
    · intro i hi
      rw [memory, finalMemory, if_pos fits]
      exact record_bytes s i hi
    · intro addr frameAway writesAway
      rw [memory, finalMemory, if_pos fits]
      exact no_action_write entry fits addr frameAway writesAway
  · rw [reference_short (Nat.lt_of_not_ge fits)]
    refine ⟨by simpa only [returnValue, if_neg fits] using value, ?_⟩
    intro addr apart
    rw [memory, finalMemory, if_neg fits]
    exact no_stack_write entry addr apart

end Discv5.Action.ARM64
