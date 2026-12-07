import Proofs.Discv5EmitDoneARM64Copy

namespace Discv5.EmitDone.ARM64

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

theorem finish_record {actual : Nat} {s v t : State} (entry : Entry actual s) (fits : Fits s)
    (out : v.readReg64 .x0 = (actionBytes s).base) (count : v.readReg64 (.gpr 20) = found s)
    (added : v.mem.read64 (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.ARM64.used s + length))
    (header : ∀ i < length, v.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 i) =
      (⟨Action.bufferHeader + Discv5.Action.ARM64.used s, length, Discv5.Action.ARM64.used s + length, kind⟩ :
        Action.Reservation).byte i)
    (boundary : Boundary s (foundStore v).mem)
    (copied : readBytes t.mem ((actionBytes s).base + 16#64) 32 =
      readBytes (foundStore v).mem (input s).base 32)
    (frame : ∀ a, ¬Within ((actionBytes s).base + 16#64) 32 a →
      t.mem.cells a = (foundStore v).mem.cells a) :
    Published s ⟨⟨Action.bufferHeader + Discv5.Action.ARM64.used s, length, Discv5.Action.ARM64.used s + length, kind⟩,
      targetBytes s, found s⟩ t := by
  have stored : (foundStore v).mem = v.mem.write64 ((actionBytes s).base + 48#64) (found s) := by
    change v.mem.write64 (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20)) = _
    rw [out, count]
  have before (a : Address) (addr : a.toNat < (actionBytes s).base.toNat) :
      ¬Within ((actionBytes s).base + 48#64) 8 a ∧ ¬Within ((actionBytes s).base + 16#64) 32 a := by
    have excluded (start width : Nat) (fit : start + width ≤ length) :
        ¬Within ((actionBytes s).base + BitVec.ofNat 64 start) width a := by
      rintro ⟨i, hi, rfl⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at addr
      have hit := offset_in (action_extent_valid entry fits) (show start + i < (actionBytes s).size by change start + i < length; omega)
      change (actionBytes s).base.toNat ≤ _ ∧ _ < (actionBytes s).base.toNat + length at hit
      omega
    exact ⟨excluded 48 8 (by decide), excluded 16 32 (by decide)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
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
        unfold Action.bufferHeader length at extent
        omega
      have iSmall : 16 + i < 2^64 := by omega
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall]; exact noWrap),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall]
      unfold Action.bufferHeader
      omega
    have apart := before _ lt
    rw [frame _ apart.2, stored, write64_outside _ _ _ _ apart.1]
  · intro i hi
    have small : i < 2^64 := by unfold targetOffset at hi; omega
    change i < 16 at hi
    have copyApart := span_excludes (actionBytes s).base small (by decide : 16 + 32 ≤ 2^64) (.inl hi)
    have foundApart := span_excludes (actionBytes s).base small (by decide : 48 + 8 ≤ 2^64) (.inl (by omega : i < 48))
    unfold Memory.read8
    rw [frame _ copyApart, stored, write64_outside _ _ _ _ foundApart]
    exact header i (by change i < 56; omega)
  · intro i hi
    have eq := congrArg (fun xs : List (BitVec 8) => xs[i]?) copied
    dsimp only at eq
    rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by rwa [readBytes_length])] at eq
    have read := Option.some.inj eq
    rw [read_at _ _ 32 i hi, read_at _ _ 32 i hi] at read
    change t.mem.read8 ((actionBytes s).base + 16#64 + BitVec.ofNat 64 i) = s.mem.read8 ((input s).base + BitVec.ofNat 64 i)
    rw [read]
    unfold Memory.read8
    rw [boundary.inputCells entry (offset_in entry.inputValid hi)]
  · rw [← read64_write64 v.mem ((actionBytes s).base + 48#64) (found s), ← stored]
    apply read_word
    intro i hi
    change t.mem.cells ((actionBytes s).base + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) =
      (foundStore v).mem.cells ((actionBytes s).base + BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame _ (span_excludes (actionBytes s).base (by omega : 48 + i < 2^64) (by decide : 16 + 32 ≤ 2^64) (.inr (by omega)))

end Discv5.EmitDone.ARM64
