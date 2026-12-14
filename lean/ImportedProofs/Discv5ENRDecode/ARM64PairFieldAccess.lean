import ImportedProofs.Discv5ENRDecode.ARM64PairSlotAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Discv5.Zero.ARM64 (Within)
open Rlp.Layout Rlp.Reference

theorem EncodedAt.intervalExtent {m encoded off bytes} (input : EncodedAt m encoded off bytes)
    {start len : Nat} (fit : start + len ≤ bytes.size) :
    (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 start).toNat + len ≤ 2 ^ 64 := by
  by_cases empty : len = 0
  · rw [empty, Nat.add_zero]
    exact Nat.le_of_lt (BitVec.isLt _)
  · have region : encoded.base.toNat + encoded.bytes ≤ 2 ^ 64 := input.sized.1
    have bytesFit := input.fits
    have startFit : encoded.base.toNat + (off + start) < 2 ^ 64 := by omega
    have offsetFit : off + start < 2 ^ 64 := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt offsetFit, Nat.mod_eq_of_lt startFit]
    omega

theorem pairFieldAccess_ofWire {base : BitVec 64} {target : Callee → BitVec 64}
    {s : State} {encoded out : Region} {off : Nat} {wire : ByteArray} {row : Record}
    (input : EncodedAt s.mem encoded off wire)
    (grants : ∀ a, encoded.Contains a → s.mem.canRead a 1 = true)
    (payload : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset)
    (count : s.readReg64 .x11 = BitVec.ofNat 64 row.length)
    (within : row.offset + row.length ≤ wire.size)
    (output : s.readReg64 .x21 = out.base) (outValid : out.Valid) (outFit : 136 ≤ out.bytes)
    (outWrite : ∀ a, out.Contains a → s.mem.canWrite a 1 = true)
    (outRead : ∀ a, out.Contains a → s.mem.canRead a 1 = true)
    (apart : encoded.Disjoint out)
    (outsideCode : ∀ i < (program base target).code.length, ¬ out.Contains (base + BitVec.ofNat 64 i))
    (loadImage : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) s.mem)
    (loadExtent : (target .loadBE).toNat + 32 ≤ 2 ^ 64)
    (aligned : s.sp.toNat % 16 = 0)
    (returnAligned : ∀ slot : PortSlot, (base + BitVec.ofNat 64 (4 * (slot.callSite + 1))).toNat % 4 = 0)
    (copyImage : Discv5.Copy.ARM64.ImageLoaded (target .copy) s.mem)
    (copyReturn : ¬ Within (target .copy) 48 (base + 0x3a8))
    (copyApart : ∀ a, Within (target .copy) 48 a → ¬ out.Contains a) :
    FieldValueAccess base target s := by
  have countFit : wire.size < 2 ^ 64 := input.countWord.1
  have nativeWidth : (s.readReg64 .x11).toNat = row.length := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, loadImage, loadExtent, aligned, returnAligned,
    copyImage, copyReturn, ?_, ?_⟩
  · rw [payload, nativeWidth]
    exact input.intervalExtent within
  · rw [payload, nativeWidth]
    exact input.intervalRead grants within
  · intro i hi
    rw [nativeWidth] at hi
    rw [payload, BitVec.add_assoc (encoded.base + BitVec.ofNat 64 off), ← BitVec.ofNat_add]
    exact input.intervalRead grants (start := row.offset + i) (n := 1) (by omega)
  · intro i n fit
    rw [output]
    exact caller_region_write _ out outValid outWrite i n (by omega)
  · rw [output]
    exact caller_region_read _ out outValid outRead 120 8 (by omega)
  · intro i hi j hj h
    exact outsideCode i hi (h.symm ▸ output.symm ▸
      Crypto.ARM64.Imported.caller_region_contains_offset _ outValid j (by omega))
  · intro a atCopy atOut
    rw [output] at atOut
    exact copyApart a atCopy (sliceInRegion outValid (off := 32) (n := 33) (by omega) atOut)
  · intro h a src dst
    have n : row.length = 33 := by
      rw [← nativeWidth, h]
      decide
    rw [output] at dst
    rw [payload, BitVec.add_assoc, ← BitVec.ofNat_add] at src
    have fit := input.fits
    exact apart a ⟨sliceInRegion input.sized.1 (off := off + row.offset) (n := 33) (by omega) src,
      sliceInRegion outValid (off := 32) (n := 33) (by omega) dst⟩

end Discv5.ENRDecode.ARM64
