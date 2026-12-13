import ImportedProofs.Secp256k1LiftX.ARM64.RejectRange
import Proofs.P256ModPow.ARMInvocation
import ImportedProofs.Secp256k1LiftX.Reference

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_inside)
open Crypto.P256.ModPow.ARM64 (mask_aligned)

def inputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 33⟩
def outputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 96⟩
def frameRegion (s : Arm64.State) : Region := stackRegion s.sp 448
def savedRegion (s : Arm64.State) : Region := stackRegion s.sp 96

structure PrefixGeometry (s : Arm64.State) : Prop where
  live : s.status = .Running
  loaded : (image s.pc).CodeLoaded s.mem
  stackSize : 448 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  inputValid : (inputRegion s).Valid
  inputSeparate : (frameRegion s).Disjoint (inputRegion s)
  inputRead : ∀ p, (inputRegion s).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (frameRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frameRegion s).Contains p → s.mem.canWrite p 1 = true

theorem savedSlice (s : Arm64.State) : regionSlice (frameRegion s) 352 96 = savedRegion s := by
  rw [frameRegion, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem PrefixGeometry.savedValid {s : Arm64.State} (c : PrefixGeometry s) :
    (savedRegion s).Valid :=
  stackRegion_valid s.sp 96 (by have bound := c.stackSize; omega)

theorem PrefixGeometry.savedInside {s : Arm64.State} (c : PrefixGeometry s) (p : Word)
    (member : (savedRegion s).Contains p) : (frameRegion s).Contains p := by
  rw [← savedSlice s] at member
  exact regionSlice_inside _ 352 96 (stackRegion_valid _ _ c.stackSize) (by change 352 + 96 ≤ 448; decide) p member

theorem PrefixGeometry.prefix {s : Arm64.State} (c : PrefixGeometry s) : PrefixEntry s := by
  have frameAlignment := stackRegion_aligned s.sp 96 c.stackAlignment (by decide)
    (by have bound := c.stackSize; omega)
  refine ⟨c.live, c.loaded, ⟨?_, mask_aligned _ frameAlignment, ?_⟩, ?_, ?_, ?_⟩
  · change (s.sp &&& 15#64 == 0#64) = true
    rw [mask_aligned _ c.stackAlignment]
    rfl
  · intro i
    exact caller_region_write s.mem (savedRegion s) c.savedValid
      (fun p hp => c.stackWrite p (c.savedInside p hp)) _ _ (by
        change 8 * i.val + 8 ≤ 96
        have := i.isLt
        omega)
  · intro i
    exact caller_region_read s.mem (savedRegion s) c.savedValid
      (fun p hp => c.stackRead p (c.savedInside p hp)) _ _ (by
        change 8 * i.val + 8 ≤ 96
        have := i.isLt
        omega)
  · apply c.inputRead
    simpa only [BitVec.add_zero] using caller_region_contains_offset (inputRegion s)
      c.inputValid 0 (by change 0 < 33; decide)
  · apply caller_outside_delta _ c.savedValid
    intro inside
    have tag : (inputRegion s).Contains (s.readReg64 .x1) := by
      simpa only [BitVec.add_zero] using caller_region_contains_offset (inputRegion s)
        c.inputValid 0 (by change 0 < 33; decide)
    exact c.inputSeparate _ ⟨c.savedInside _ inside, tag⟩

open Crypto.P256.PointLoad.ARM64 (CoordinateGrants ReadCoordinate read_coordinate
  modulusGrants modulusWordsAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead read64_eq_of_cells)
open Crypto.Kzg.FrFromDigest (decodeWord)
open AES128GHASH.RV64 (octets)

theorem PrefixGeometry.coordinateGrant {s : Arm64.State} (c : PrefixGeometry s) :
    CoordinateGrants (coordinatePointer (afterTag s)) := by
  have outcome := tag_outcome s c.prefix
  have ptr := coordinate_pointer (afterTag s)
  have available (i : Nat) (inside : i + 8 ≤ 32) :
      (coordinatePointer (afterTag s)).mem.canRead
        ((coordinatePointer (afterTag s)).readReg64 .x15 + BitVec.ofNat 64 i) 8 = true := by
    rw [ptr.1, ptr.2.1, outcome.input, outcome.memory]
    apply writeWords_canRead
    have grant := caller_region_read s.mem (inputRegion s) c.inputValid c.inputRead (1 + i) 8
      (by change 1 + i + 8 ≤ 33; omega)
    simpa only [inputRegion, BitVec.ofNat_add, BitVec.add_assoc] using grant
  exact ⟨by simpa only [BitVec.add_zero] using available 0 (by decide),
    available 8 (by decide), available 16 (by decide), available 24 (by decide)⟩

theorem PrefixGeometry.savedAwayInput {s : Arm64.State} (c : PrefixGeometry s)
    (p : Word) (inside : (inputRegion s).Contains p) : 96 ≤ (p - (s.sp - 96#64)).toNat := by
  apply caller_outside_delta _ c.savedValid
  exact fun hit => c.inputSeparate _ ⟨c.savedInside _ hit, inside⟩

theorem PrefixGeometry.coordinateUnchanged {s : Arm64.State} (c : PrefixGeometry s) :
    Crypto.Kzg.FrFromDigest.digestWords (afterTag s).mem ((afterTag s).readReg64 .x20 + 1#64) =
      Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64) := by
  have outcome := tag_outcome s c.prefix
  rw [outcome.memory, outcome.input]
  have word (i : Nat) (bound : i + 8 ≤ 32) :
      decodeWord (frameMem s 96#64) (s.readReg64 .x1 + 1#64 + BitVec.ofNat 64 i) =
        decodeWord s.mem (s.readReg64 .x1 + 1#64 + BitVec.ofNat 64 i) := by
    unfold decodeWord octets
    congr 2
    apply List.map_congr_left
    intro j member
    have jBound := List.mem_range.mp member
    unfold Arm64.Memory.read8
    congr 1
    rw [reads_saved_byte s _]
    apply c.savedAwayInput
    have member := caller_region_contains_offset (inputRegion s) c.inputValid (1 + i + j)
      (by change 1 + i + j < 33; omega)
    simpa only [inputRegion, BitVec.ofNat_add, BitVec.add_assoc] using member
  have first : decodeWord (frameMem s 96#64) (s.readReg64 .x1 + 1#64) =
      decodeWord s.mem (s.readReg64 .x1 + 1#64) := by
    simpa only [BitVec.add_zero] using word 0 (by decide)
  unfold Crypto.Kzg.FrFromDigest.digestWords
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

def modulusRegion (s : Arm64.State) : Region :=
  ⟨s.pc + BitVec.ofNat 64 modulusOffset, 32⟩

structure ModulusGeometry (s : Arm64.State) : Prop where
  valid : (modulusRegion s).Valid
  stackSeparate : (frameRegion s).Disjoint (modulusRegion s)
  read : ∀ p, (modulusRegion s).Contains p → s.mem.canRead p 1 = true
  value : (readLimbs s.mem (modulusRegion s).base).value = prime

theorem PrefixGeometry.coordinateLoaded {s : Arm64.State} (c : PrefixGeometry s) :
    (coordinateRead (afterTag s)).mem = frameMem s 96#64 ∧
      (coordinateRead (afterTag s)).readReg64 .x28 = (modulusRegion s).base := by
  have tag := tag_outcome s c.prefix
  have ptr := coordinate_pointer (afterTag s)
  have registers := coordinate_pointer_frame (afterTag s)
  have read : ReadCoordinate (coordinatePointer (afterTag s)) (coordinateRead (afterTag s)) :=
    read_coordinate _ c.coordinateGrant
  exact ⟨read.memory.trans (ptr.2.1.trans tag.memory),
    read.pool.trans (registers.2.2.2.2.2.trans tag.modulus)⟩

theorem ModulusGeometry.rangeResources {s : Arm64.State} (c : PrefixGeometry s)
    (m : ModulusGeometry s) :
    modulusGrants (coordinateRead (afterTag s)) ∧
      (modulusWordsAt (coordinateRead (afterTag s))).value = prime := by
  obtain ⟨setMem, pointer⟩ := c.coordinateLoaded
  have grant (i : Nat) (bound : i + 8 ≤ 32) :
      (coordinateRead (afterTag s)).mem.canRead
        ((coordinateRead (afterTag s)).readReg64 .x28 + BitVec.ofNat 64 i) 8 = true := by
    rw [setMem, pointer]
    apply writeWords_canRead
    exact caller_region_read _ _ m.valid m.read i 8 bound
  have word (i : Nat) (bound : i + 8 ≤ 32) :
      (frameMem s 96#64).read64 ((modulusRegion s).base + BitVec.ofNat 64 i) =
        s.mem.read64 ((modulusRegion s).base + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    apply reads_saved_byte
    apply caller_outside_delta _ c.savedValid
    intro inside
    have modCell := caller_region_contains_offset (modulusRegion s) m.valid (i + j.val)
      (by change i + j.val < 32; have := j.isLt; omega)
    exact m.stackSeparate _ ⟨c.savedInside _ inside,
      by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using modCell⟩
  have low : (frameMem s 96#64).read64 (modulusRegion s).base =
      s.mem.read64 (modulusRegion s).base := by
    simpa only [BitVec.add_zero] using word 0 (by decide)
  refine ⟨⟨?_, grant 8 (by decide), grant 16 (by decide), grant 24 (by decide)⟩, ?_⟩
  · simpa only [BitVec.add_zero] using grant 0 (by decide)
  · unfold modulusWordsAt
    rw [setMem, pointer, low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]
    exact m.value

theorem invalid_range_from_entry {s : Arm64.State} (c : PrefixGeometry s)
    (m : ModulusGeometry s) (tag : s.mem.read8 (s.readReg64 .x1) = 2#8 ∨
      s.mem.read8 (s.readReg64 .x1) = 3#8)
    (outside : prime ≤ (Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64)).value) :
    InvalidRangeResult s := by
  obtain ⟨grants, value⟩ := m.rangeResources c
  apply invalid_range_replay s c.prefix
  refine ⟨tag, c.coordinateGrant, grants, ?_⟩
  rw [c.coordinateUnchanged, value]
  exact Nat.not_lt.mpr outside

end Discv5.Imported.Secp256k1LiftX.ARM64
