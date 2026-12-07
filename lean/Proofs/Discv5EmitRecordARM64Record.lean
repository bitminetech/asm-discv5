import Proofs.Discv5EmitRecordARM64Copy

namespace Discv5.EmitRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (Within readBytes readBytes_length)
open Discv5.Bucket.ARM64 (offset_in read64_write64 write64_outside)

set_option maxRecDepth 5000
set_option maxHeartbeats 700000

private theorem span_excludes (a : Address) {i start width : Nat} (small : i < 2^64)
    (fit : start + width ≤ 2^64) (apart : i < start ∨ start + width ≤ i) :
    ¬Within (a + BitVec.ofNat 64 start) width (a + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, same⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show start + j < 2^64 by omega)] at eq
  omega

private theorem read_at (m : Memory) (a : Address) (n i : Nat) (within : i < n) :
    (readBytes m a n)[i]'(by rwa [readBytes_length]) = m.read8 (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]
      rfl
    | succ i =>
      change (readBytes m (a + 1#64) n)[i]'(by rw [readBytes_length]; omega) = m.read8 (a + BitVec.ofNat 64 (i + 1))
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        Nat.add_comm 1 i]

theorem finish_record {actual : Nat} {s v t : State} {bytes : ByteArray} (entry : Entry actual s) (fits : Fits s)
    (out : v.readReg64 .x0 = (actionBytes s).base) (count : v.readReg64 (.gpr 20) = s.mem.read64 (lengthField s))
    (size : bytes.size = cachedLength s)
    (cached : ∀ i < bytes.size, s.mem.read8 ((input s).base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec)
    (added : v.mem.read64 (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.ARM64.used s + (length (cachedLength s))))
    (header : ∀ i < (length (cachedLength s)), v.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 i) =
      (⟨Action.bufferHeader + Discv5.Action.ARM64.used s, (length (cachedLength s)), Discv5.Action.ARM64.used s + (length (cachedLength s)), kind⟩ :
        Action.Reservation).byte i)
    (boundary : Boundary s (lengthStore v).mem)
    (copied : readBytes t.mem ((actionBytes s).base + 24#64) (cachedLength s) =
      readBytes (lengthStore v).mem (input s).base (cachedLength s))
    (frame : ∀ a, ¬Within ((actionBytes s).base + 24#64) (cachedLength s) a →
      t.mem.cells a = (lengthStore v).mem.cells a) :
    Published s ⟨⟨Action.bufferHeader + Discv5.Action.ARM64.used s, (length (cachedLength s)), Discv5.Action.ARM64.used s + (length (cachedLength s)), kind⟩,
      bytes⟩ t := by
  have lengthFits := (record_length_bounds (cachedLength s)).1
  have minimum : 16 + 8 ≤ length (cachedLength s) := by omega
  have bytesBound : cachedLength s ≤ 300 := entry.lengthLimit
  have fullSmall : 24 + cachedLength s ≤ 2^64 := by omega
  have capacity := (record_length_bounds (cachedLength s)).2.1
  have stored : (lengthStore v).mem = v.mem.write64 ((actionBytes s).base + 16#64) (s.mem.read64 (lengthField s)) := by
    change v.mem.write64 (v.readReg64 .x0 + 16#64) (v.readReg64 (.gpr 20)) = _
    rw [out, count]
  have before (a : Address) (addr : a.toNat < (actionBytes s).base.toNat) :
      ¬Within ((actionBytes s).base + 16#64) 8 a ∧ ¬Within ((actionBytes s).base + 24#64) (cachedLength s) a := by
    have excluded (start width : Nat) (fit : start + width ≤ (length (cachedLength s))) :
        ¬Within ((actionBytes s).base + BitVec.ofNat 64 start) width a := by
      rintro ⟨i, hi, rfl⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at addr
      have hit := offset_in (action_extent_valid entry fits) (show start + i < (actionBytes s).size by change start + i < (length (cachedLength s)); omega)
      change (actionBytes s).base.toNat ≤ _ ∧ _ < (actionBytes s).base.toNat + (length (cachedLength s)) at hit
      omega
    exact ⟨excluded 16 8 minimum, excluded 24 (cachedLength s) lengthFits⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← added]
    apply read_word
    intro i hi
    have eq : (usedWord s).base + BitVec.ofNat 64 i =
        Discv5.Action.ARM64.buffer s + BitVec.ofNat 64 (16 + i) := by
      change Discv5.Action.ARM64.buffer s + 16#64 + BitVec.ofNat 64 i = _
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have lt : ((usedWord s).base + BitVec.ofNat 64 i).toNat < (actionBytes s).base.toNat := by
      rw [eq, action_base_nat entry fits]
      have extent := available_extent entry fits
      have valid := entry.bufferValid
      change (Discv5.Action.ARM64.buffer s).toNat + actual ≤ 2^64 at valid
      have noWrap : (Discv5.Action.ARM64.buffer s).toNat + (16 + i) < 2^64 := by
        unfold Action.bufferHeader at extent
        omega
      have iSmall : 16 + i < 2^64 := by omega
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall]; exact noWrap),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall]
      unfold Action.bufferHeader
      omega
    have apart := before _ lt
    rw [frame _ apart.2, stored, write64_outside _ _ _ _ apart.1]
  · intro i hi
    have small : i < 2^64 := by unfold lengthOffset at hi; omega
    change i < 16 at hi
    have copyApart := span_excludes (actionBytes s).base small fullSmall (.inl (by omega))
    have foundApart := span_excludes (actionBytes s).base small (by decide : 16 + 8 ≤ 2^64) (.inl hi)
    unfold Memory.read8
    rw [frame _ copyApart, stored, write64_outside _ _ _ _ foundApart]
    exact header i (by omega)
  · have value : s.mem.read64 (lengthField s) = BitVec.ofNat 64 bytes.size := by
      rw [size]
      unfold cachedLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change t.mem.read64 ((actionBytes s).base + 16#64) = _
    rw [← value, ← read64_write64 v.mem ((actionBytes s).base + 16#64) (s.mem.read64 (lengthField s)), ← stored]
    apply read_word
    intro i hi
    change t.mem.cells ((actionBytes s).base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) =
      (lengthStore v).mem.cells ((actionBytes s).base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame _ (span_excludes (actionBytes s).base (by omega : 16+i < 2^64) fullSmall (.inl (by omega)))
  · intro i hi
    have fitsI : i < cachedLength s := size ▸ hi
    have eq := congrArg (fun xs : List (BitVec 8) => xs[i]?) copied
    dsimp only at eq
    rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by rwa [readBytes_length])] at eq
    have read := Option.some.inj eq
    rw [read_at _ _ _ i fitsI, read_at _ _ _ i fitsI] at read
    rw [show BitVec.ofNat 64 (dataOffset+i) = 24#64 + BitVec.ofNat 64 i from BitVec.ofNat_add 24 i, ← BitVec.add_assoc, read]
    rw [← cached i hi]
    unfold Memory.read8
    rw [boundary.inputCells entry (offset_in (input_valid entry) fitsI)]
  · intro i lower upper
    rw [size] at lower upper
    change 24 + cachedLength s ≤ i at lower
    have small : i < 2^64 := by omega
    have copyApart := span_excludes (actionBytes s).base small fullSmall (.inr lower)
    have storeApart := span_excludes (actionBytes s).base small (by decide : 16+8 ≤ 2^64) (.inr (by omega))
    unfold Memory.read8
    rw [frame _ copyApart, stored, write64_outside _ _ _ _ storeApart]
    have byte := header i upper
    unfold Action.Reservation.byte at byte
    rw [if_neg (by omega : ¬i < 8), if_neg (by unfold Action.actionHeader; omega)] at byte
    exact byte

end Discv5.EmitRecord.ARM64
