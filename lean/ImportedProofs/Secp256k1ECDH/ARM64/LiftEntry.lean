import ImportedProofs.Secp256k1ECDH.ARM64.Admission

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint readGrant_slice writeGrant_slice)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Secp256k1LiftX.ARM64 (LiftEntry frameRegion outputRegion inputRegion linkedRegion LimbSlot)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem Entry.liftFrame {s : State} (h : Entry s) :
    frameRegion (liftState s) = regionSlice (stack s) 480 448 := by
  unfold frameRegion stack
  rw [h.liftRegisters.sp, stackRegion_slice _ _ _ _ (by decide)]
  unfold stackRegion
  simp only [BitVec.sub_sub]
  rfl

theorem Entry.liftPoint {s : State} (h : Entry s) :
    outputRegion (liftState s) = regionSlice (stack s) 960 96 := by
  unfold outputRegion stack
  rw [h.liftRegisters.work, h.liftRegisters.sp, stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem Entry.liftMemoryOutsideStack {s : State} (h : Entry s) (p : Word)
    (outside : ¬ (stack s).Contains p) : (liftState s).mem.cells p = s.mem.cells p := by
  have saved : stackRegion s.sp 96 = regionSlice (stack s) 1216 96 :=
    (stackRegion_slice s.sp 1312 1216 96 (by decide)).symm
  rw [h.liftRegisters.memory]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta (stackRegion s.sp 96)
    (stackRegion_valid _ _ (by have := h.stackSize; omega)) p
    (fun hit => outside (regionSlice_inside _ 1216 96 h.stackGrant.toReadable.valid
      (by change 1216 + 96 ≤ 1312; decide) p (saved ▸ hit))))

theorem Entry.liftEntry {s : State} (h : Entry s) : LiftEntry (liftState s) := by
  let t := liftState s
  have r := h.liftRegisters
  have hFrame : frameRegion t = regionSlice (stack s) 480 448 := h.liftFrame
  have hPoint : outputRegion t = regionSlice (stack s) 960 96 := h.liftPoint
  have hInput : inputRegion t = input s := by unfold inputRegion input; rw [r.peer]
  have hImage : linkedRegion t.pc = LiftImage s := by rw [r.pc]; rfl
  have frameToStack p (hp : (frameRegion t).Contains p) : (stack s).Contains p :=
    regionSlice_inside _ 480 448 h.stackGrant.toReadable.valid
      (by change 480 + 448 ≤ 1312; decide) p (hFrame ▸ hp)
  have pointToStack p (hp : (outputRegion t).Contains p) : (stack s).Contains p :=
    regionSlice_inside _ 960 96 h.stackGrant.toReadable.valid
      (by change 960 + 96 ≤ 1312; decide) p (hPoint ▸ hp)
  have imageToLinked p (hp : (LiftImage s).Contains p) : (linked s).Contains p :=
    regionSlice_inside _ 0xa10 0x10b8 h.imageGrant.valid
      (by change 0xa10 + 0x10b8 ≤ 0x1ac8; decide) p (lift_image s ▸ hp)
  have imageValid : (LiftImage s).Valid := by
    rw [lift_image]
    exact regionSlice_valid _ _ _ h.imageGrant.valid (by change 0xa10 + 0x10b8 ≤ 0x1ac8; decide)
  have imageUnchanged p (hp : (LiftImage s).Contains p) :
      t.mem.cells p = s.mem.cells p :=
    h.liftMemoryOutsideStack p (fun hs => h.stackCode p ⟨hs, imageToLinked p hp⟩)
  have read p (hp : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    rw [r.memory]
    exact writeWords_canRead _ _ _ _ _ _ hp
  have write p (hp : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
    rw [r.memory]
    exact (writeWords_canWrite _ _ _ _ _ _).trans hp
  have code (routine : Secp256k1LiftX.ARM64.Routine) :
      (Secp256k1LiftX.ARM64.images t.pc routine).CodeLoaded t.mem := by
    rw [r.pc]
    exact h.liftReplay.keeps_code (h.code (.lift routine))
  have size : 448 ≤ t.sp.toNat := by
    rw [r.sp, BitVec.toNat_sub_of_le]
    · change 448 ≤ s.sp.toNat - 384
      have := h.stackSize
      omega
    · change (384 : Nat) ≤ s.sp.toNat
      have := h.stackSize
      omega
  have spAligned : t.sp.toNat % 16 = 0 := by
    rw [r.sp]
    exact stackRegion_aligned s.sp 384 h.stackAligned (by decide) (by have := h.stackSize; omega)
  have pcAligned : t.pc.toNat % 8 = 0 := by
    have noWrap : s.pc.toNat + 0xa10 < 2 ^ 64 := by
      have := h.imageGrant.valid
      change s.pc.toNat + 0x1ac8 ≤ 2 ^ 64 at this
      omega
    rw [r.pc, liftBase, BitVec.toNat_add]
    change (s.pc.toNat + 0xa10) % (2 ^ 64) % 8 = 0
    rw [Nat.mod_eq_of_lt noWrap]
    have := h.codeAlignment
    omega
  refine ⟨⟨r.live, code .lift, size, spAligned, hInput.symm ▸ h.inputGrant.valid,
    fun p hp => h.stackInput p ⟨frameToStack p hp.1, hInput ▸ hp.2⟩,
    fun p hp => read p (h.inputGrant.bytes p (hInput ▸ hp)),
    fun p hp => read p (h.stackGrant.toReadable.bytes p (frameToStack p hp)),
    fun p hp => write p (h.stackGrant.writes p (frameToStack p hp))⟩,
    code,
    ⟨hImage.symm ▸ imageValid,
      fun p hp => read p (h.imageGrant.bytes p (imageToLinked p (hImage ▸ hp)))⟩,
    ⟨⟨?_, fun p hp => read p (h.stackGrant.toReadable.bytes p (pointToStack p hp))⟩,
      fun p hp => write p (h.stackGrant.writes p (pointToStack p hp))⟩,
    fun p hp => h.stackCode p ⟨frameToStack p hp.1, imageToLinked p (hImage ▸ hp.2)⟩,
    fun p hp => h.stackCode p ⟨pointToStack p hp.1, imageToLinked p (hImage ▸ hp.2)⟩,
    ?_, pcAligned, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPoint]
    exact regionSlice_valid _ _ _ h.stackGrant.toReadable.valid (by change 960 + 96 ≤ 1312; decide)
  · rw [hFrame, hPoint]
    exact regionSlices_disjoint _ _ _ _ _ h.stackGrant.toReadable.valid
      (by decide) (by change 960 + 96 ≤ 1312; decide)
  · have same := read_limbs_on imageValid imageUnchanged 0xf28 (by change 0xf28 + 32 ≤ 0x10b8; decide)
    change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem ((linkedRegion t.pc).base + 0xf28#64)).value = _
    rw [hImage, same]
    exact h.modulus
  · have same := read_word_on imageValid imageUnchanged 0xf48 (by change 0xf48 + 8 ≤ 0x10b8; decide)
    change t.mem.read64 (((linkedRegion t.pc).base + 0xf28#64) + 32#64) = _
    rw [hImage, BitVec.add_assoc]
    exact same.trans h.inverse
  · have same := read_limbs_on imageValid imageUnchanged 0xf50 (by change 0xf50 + 32 ≤ 0x10b8; decide)
    change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem ((linkedRegion t.pc).base + 0xf50#64)).value = _
    rw [hImage, same]
    exact h.one
  · have same := read_limbs_on imageValid imageUnchanged 0xf70 (by change 0xf70 + 32 ≤ 0x10b8; decide)
    change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem ((linkedRegion t.pc).base + 0xf70#64)).value = _
    rw [hImage, same]
    exact h.r2
  · have same := read_limbs_on imageValid imageUnchanged 0x1058 (by change 0x1058 + 32 ≤ 0x10b8; decide)
    change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem ((linkedRegion t.pc).base + 0x1058#64)).value = _
    rw [hImage, same]
    exact h.seven
  · have same := read_limbs_on imageValid imageUnchanged 0x1098 (by change 0x1098 + 32 ≤ 0x10b8; decide)
    change (Crypto.P256.ModAdd.ARM64.readLimbs t.mem ((linkedRegion t.pc).base + 0x1098#64)).value = _
    rw [hImage, same]
    exact h.exponent

end Discv5.Imported.Secp256k1ECDH.ARM64
