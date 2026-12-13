import ImportedProofs.Secp256k1PointAffine.ARM64.AfterPowerMemory

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint
  disjoint_subsets readGrant_slice writeGrant_slice stackRegion_aligned)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs ReadBlock WriteBlock)

private theorem sliceRead {m : Arm64.Memory} {r : Region} (h : Readable m r)
    (off len : Nat) (fit : off + len ≤ r.bytes) : Readable m (regionSlice r off len) :=
  ⟨regionSlice_valid _ _ _ h.valid fit, readGrant_slice _ _ _ _ h.valid fit h.bytes⟩

private theorem sliceWrite {m : Arm64.Memory} {r : Region} (h : Writable m r)
    (off len : Nat) (fit : off + len ≤ r.bytes) : Writable m (regionSlice r off len) :=
  ⟨sliceRead h.toReadable off len fit, writeGrant_slice _ _ _ _ h.toReadable.valid fit h.writes⟩

theorem WrapperEntry.powerStackInside {s : Arm64.State} (h : WrapperEntry s) :
    ∀ p, (regionSlice (callStack s) 0 192).Contains p → (callStack s).Contains p :=
  regionSlice_inside _ 0 192 h.stack.toReadable.valid (by change _ ≤ 320; decide)

theorem WrapperEntry.fieldInside {s : Arm64.State} (h : WrapperEntry s) :
    ∀ p, (fieldRecord s).Contains p → (callImage s).Contains p :=
  regionSlice_inside _ _ 72 h.codeValid (by change _ ≤ 0x738; decide)

theorem WrapperEntry.afterOutput {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) : Writable first.out.mem (callOutput s) :=
  h.afterPower_write first _ h.output
    (h.afterPower_read first _ (h.power_read _ h.output.toReadable)
      (fun _ hit => .inr (.inr hit))
      (disjoint_subsets h.stackOutput h.powerStackInside (fun _ hit => hit)))

theorem WrapperEntry.afterInput {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) : Readable first.out.mem (callInput s) :=
  h.afterPower_read first _ (h.power_read _ h.point) (fun _ hit => .inl (.inl hit))
    (disjoint_subsets h.stackPoint h.powerStackInside (fun _ hit => hit))

theorem WrapperEntry.afterField {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) : Readable first.out.mem (fieldRecord s) :=
  h.afterPower_read first _ (h.power_read _ h.field) (fun p hit => .inl (.inr (h.fieldInside p hit)))
    (disjoint_subsets h.stackCode h.powerStackInside h.fieldInside)

theorem WrapperEntry.afterStackSlice {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (off len : Nat) (away : 192 ≤ off) (fit : off + len ≤ 320) :
    Readable first.out.mem (regionSlice (callStack s) off len) :=
  h.afterPower_read first _ (sliceRead (h.power_read _ h.stack.toReadable) off len fit)
    (fun p hit => .inr (.inl (regionSlice_inside _ _ _ h.stack.toReadable.valid fit p hit)))
    (regionSlices_disjoint _ _ _ _ _ h.stack.toReadable.valid away fit)

theorem WrapperEntry.afterSlots {s : Arm64.State} (h : WrapperEntry s) (first : PrefixReplay h.prefix)
    (slot : CoordinateSlot) : Readable first.out.mem (slot.region first.out) := by
  rw [first.registers.region]
  cases slot
  · exact sliceRead (h.afterOutput first).toReadable 0 32 (by change _ ≤ 64; decide)
  · exact sliceRead (h.afterOutput first).toReadable 32 32 (by change _ ≤ 64; decide)
  · exact sliceRead (h.afterInput first) 0 32 (by change _ ≤ 96; decide)
  · exact sliceRead (h.afterInput first) 32 32 (by change _ ≤ 96; decide)
  · exact h.afterPower_inverse first
  · exact h.afterStackSlice first 192 32 (by decide) (by decide)
  · exact sliceRead (h.afterField first) 0 32 (by change _ ≤ 72; decide)
  · exact sliceRead (h.afterField first) 32 32 (by change _ ≤ 72; decide)

private theorem blockRead (m : Arm64.Memory) (addr : Word)
    (h : Readable m ⟨addr, 32⟩) : ReadBlock m addr := by
  constructor
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read _ _ h.valid h.bytes 0 8 (by change _ ≤ 32; decide)
  · exact caller_region_read _ _ h.valid h.bytes 8 8 (by change _ ≤ 32; decide)
  · exact caller_region_read _ _ h.valid h.bytes 16 8 (by change _ ≤ 32; decide)
  · exact caller_region_read _ _ h.valid h.bytes 24 8 (by change _ ≤ 32; decide)

private theorem blockWrite (m : Arm64.Memory) (addr : Word)
    (h : Writable m ⟨addr, 32⟩) : WriteBlock m addr := by
  constructor
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_write _ _ h.toReadable.valid h.writes 0 8 (by change _ ≤ 32; decide)
  · exact caller_region_write _ _ h.toReadable.valid h.writes 8 8 (by change _ ≤ 32; decide)
  · exact caller_region_write _ _ h.toReadable.valid h.writes 16 8 (by change _ ≤ 32; decide)
  · exact caller_region_write _ _ h.toReadable.valid h.writes 24 8 (by change _ ≤ 32; decide)

theorem WrapperEntry.afterReadBlock {s : Arm64.State} (h : WrapperEntry s) (first : PrefixReplay h.prefix)
    (slot : CoordinateSlot) : ReadBlock first.out.mem (slot.address first.out) :=
  blockRead _ _ (h.afterSlots first slot)

theorem WrapperEntry.afterOutputBlocks {s : Arm64.State} (h : WrapperEntry s) (first : PrefixReplay h.prefix) :
    WriteBlock first.out.mem (CoordinateSlot.outputX.address first.out) ∧
      WriteBlock first.out.mem (CoordinateSlot.outputY.address first.out) := by
  have out := h.afterOutput first
  constructor <;> apply blockWrite
  · change Writable first.out.mem (CoordinateSlot.outputX.region first.out)
    rw [first.registers.region]
    exact sliceWrite out 0 32 (by change _ ≤ 64; decide)
  · change Writable first.out.mem (CoordinateSlot.outputY.region first.out)
    rw [first.registers.region]
    exact sliceWrite out 32 32 (by change _ ≤ 64; decide)

theorem WrapperEntry.afterExitGrants {s : Arm64.State} (h : WrapperEntry s) (first : PrefixReplay h.prefix) :
    ExitGrants first.out := by
  have read := h.afterStackSlice first 224 96 (by decide) (by decide)
  rw [← save_slice] at read
  have base : first.out.sp + 64#64 = (saveRegion s).base := by
    rw [first.registers.stack]
    unfold localStack saveRegion
    change s.sp - 160#64 + 64#64 = s.sp - 96#64
    bv_omega
  constructor
  · rw [base]
    exact Crypto.P256.ModPow.ARM64.mask_aligned _
      (stackRegion_aligned s.sp 96 h.stackAligned (by decide) (by have := h.stackSize; omega))
  · intro i
    rw [base]
    exact caller_region_read _ _ read.valid read.bytes (8 * i.val) 8 (by change _ ≤ 96; omega)

end Discv5.Imported.Secp256k1PointAffine.ARM64
