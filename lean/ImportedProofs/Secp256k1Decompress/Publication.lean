import ImportedProofs.Secp256k1Decompress.ARM64.PublishedBytes
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1Decompress

open Arm64 (Memory rev64)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs wordAt writeLimbs)
open Crypto.P256.PointLoad (read_limbs_on)

def bigEndianWord (m : Memory) (base : BitVec 64) (i : Nat) : BitVec 64 :=
  rev64 (m.read64 (base + BitVec.ofNat 64 (8 * (3 - i))))

def writeCoordinate (m : Memory) (source target : BitVec 64) : Memory :=
  writeWords m target (bigEndianWord m source) 4

set_option maxHeartbeats 2000000 in
theorem write_coordinate_eq (m : Memory) (base target : BitVec 64) :
    writeCoordinate m base target = writeLimbs m target (ARM64.reversed (readLimbs m base)) := by
  have words (i : Nat) (bound : i < 4) :
      bigEndianWord m base i = wordAt (ARM64.reversed (readLimbs m base)) i := by
    interval_cases i <;> try rfl
    simp only [bigEndianWord, Nat.reduceSub, Nat.mul_zero, BitVec.add_zero]
    rfl
  unfold writeCoordinate writeLimbs
  have written (n : Nat) (bound : n ≤ 4) :
      writeWords m target (bigEndianWord m base) n =
        writeWords m target (wordAt (ARM64.reversed (readLimbs m base))) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [writeWords, writeWords, ih (by omega), words n (by omega)]
  exact written 4 (by decide)

theorem coordinate_frame (m : Memory) (source : BitVec 64) (target : Region) (p : BitVec 64)
    (size : target.bytes = 32) (valid : target.Valid) (outside : ¬ target.Contains p) :
    (writeCoordinate m source target.base).cells p = m.cells p := by
  have far := caller_outside_delta target valid p outside
  rw [size] at far
  exact writeWords_outside _ _ _ _ _ far

def coordinateAt (m : Memory) (base : BitVec 64) : List UInt8 :=
  List.ofFn fun i : Fin 32 => UInt8.ofBitVec (m.read8 (base + BitVec.ofNat 64 i.val))

theorem coordinate_at_value (m : Memory) (base : BitVec 64) (value : Nat)
    (exactBytes : ∀ i : Fin 32, m.read8 (base + BitVec.ofNat 64 i.val) =
      BitVec.ofNat 8 (value >>> (8 * (31 - i.val)))) : coordinateAt m base = coordinateBytes value := by
  apply List.ext_getElem
  · simp [coordinateAt, coordinateBytes]
  · intro i left _
    have small : i < 32 := by simpa only [coordinateAt, List.length_ofFn] using left
    simp only [coordinateAt, coordinateBytes, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [exactBytes ⟨i, small⟩]
    rfl

theorem published_pair (m : Memory) (stack output : Region) (yoff : Nat) (xAddress : BitVec 64)
    (size : output.bytes = 64) (stackValid : stack.Valid) (outputValid : output.Valid)
    (noAlias : stack.Disjoint output) (yFits : yoff + 32 ≤ stack.bytes) :
    let yAddress := stack.base + BitVec.ofNat 64 yoff
    let first := writeCoordinate m xAddress output.base
    let final := writeCoordinate first yAddress (output.base + 32#64)
    coordinateAt final output.base ++ coordinateAt final (output.base + 32#64) =
      coordinateBytes (readLimbs m xAddress).value ++ coordinateBytes (readLimbs m yAddress).value ∧
    ∀ p, ¬ output.Contains p → final.cells p = m.cells p := by
  let yAddress := stack.base + BitVec.ofNat 64 yoff
  let xOut : Region := ⟨output.base, 32⟩
  let yOut := regionSlice output 32 32
  have xFit : 0 + 32 ≤ output.bytes := by rw [size]; decide
  have yFit : 32 + 32 ≤ output.bytes := by rw [size]
  have xSlice : xOut = regionSlice output 0 32 := by
    unfold xOut regionSlice
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have xValid : xOut.Valid := by rw [xSlice]; exact regionSlice_valid output 0 32 outputValid xFit
  have yValid := regionSlice_valid output 32 32 outputValid yFit
  let first := writeCoordinate m xAddress xOut.base
  let final := writeCoordinate first yAddress yOut.base
  change coordinateAt final xOut.base ++ coordinateAt final yOut.base =
    coordinateBytes (readLimbs m xAddress).value ++ coordinateBytes (readLimbs m yAddress).value ∧
    ∀ p, ¬ output.Contains p → final.cells p = m.cells p
  have same (p : BitVec 64) (inside : stack.Contains p) : first.cells p = m.cells p :=
    coordinate_frame m xAddress xOut p rfl xValid (fun hit =>
      noAlias p ⟨inside, regionSlice_inside _ _ _ outputValid xFit p (xSlice ▸ hit)⟩)
  have serialY : readLimbs first yAddress = readLimbs m yAddress := read_limbs_on stackValid same yoff yFits
  constructor
  · have xBytes : coordinateAt final xOut.base = coordinateBytes (readLimbs m xAddress).value := by
      apply coordinate_at_value
      intro i
      let p := xOut.base + BitVec.ofNat 64 i.val
      have inside : xOut.Contains p := caller_region_contains_offset _ xValid _ i.isLt
      have separate := regionSlices_disjoint _ 0 32 32 32 outputValid (by decide) yFit
      have keep := coordinate_frame first yAddress yOut p rfl yValid (fun hit => separate p ⟨xSlice ▸ inside, hit⟩)
      change final.read8 p = _
      rw [read8_of_cell p keep]
      change (writeCoordinate m xAddress xOut.base).read8 p = _
      rw [write_coordinate_eq]
      exact ARM64.written_coordinate_byte _ _ _ i
    have yBytes : coordinateAt final yOut.base = coordinateBytes (readLimbs m yAddress).value := by
      apply coordinate_at_value
      intro i
      change (writeCoordinate first yAddress yOut.base).read8 _ = _
      rw [write_coordinate_eq, ARM64.written_coordinate_byte, serialY]
    rw [xBytes, yBytes]
  · intro p outside
    have xAway : ¬ xOut.Contains p := fun hit => outside (regionSlice_inside _ _ _ outputValid xFit p (xSlice ▸ hit))
    have yAway : ¬ yOut.Contains p := fun hit => outside (regionSlice_inside _ _ _ outputValid yFit p hit)
    exact (coordinate_frame first yAddress yOut p rfl yValid yAway).trans
      (coordinate_frame m xAddress xOut p rfl xValid xAway)

end Discv5.Imported.Secp256k1Decompress
