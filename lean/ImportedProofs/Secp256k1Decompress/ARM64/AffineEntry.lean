import ImportedProofs.Secp256k1Decompress.ARM64.AffineCall
import ImportedProofs.Secp256k1Decompress.ARM64.Reject
import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperEntry

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice regionSlice_valid regionSlice_inside
  regionSlices_disjoint stackRegion_aligned)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.P256.ModPow (encodeMont)
open Secp256k1LiftX (ProjectivePoint montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint LimbSlot outputRegion)
open Secp256k1PointAffine.ARM64 (WrapperEntry callStack callInput callOutput callImage fieldRecord exponentRecord
  modulusOffset exponentOffset)

structure AffineRegions (s u : State) : Prop where
  frame : callStack u = regionSlice (stack s) 128 320
  point : callInput u = regionSlice (stack s) 448 96
  result : callOutput u = regionSlice (stack s) 544 64
  image : callImage u = regionSlice (linked s) 0x1430 0x738
  field : fieldRecord u = regionSlice (linked s) 0x19f8 72
  exponent : exponentRecord u = regionSlice (linked s) 0x1b48 32

set_option maxRecDepth 10000 in

theorem affine_regions {s t : State} (pc : t.pc = s.pc + 0x38#64)
    (sp : t.sp = s.sp - 256#64) : AffineRegions s (affineState t) := by
  have prepared := prepare_affine t
  have base : (affineState t).pc = s.pc + 0x1430#64 := by
    rw [prepared.pc, pc, BitVec.add_assoc]
    rfl
  constructor
  · unfold callStack
    rw [prepared.stack, sp, show stack s = stackRegion s.sp 704 from rfl,
      stackRegion_slice s.sp 704 128 320 (by decide)]
    change (⟨s.sp - 256#64 - 320#64, 320⟩ : Region) = ⟨s.sp - 576#64, 320⟩
    rw [BitVec.sub_sub]
    rfl
  · unfold callInput
    rw [prepared.input, sp, show stack s = stackRegion s.sp 704 from rfl,
      stackRegion_slice s.sp 704 448 96 (by decide)]
  · unfold callOutput
    rw [prepared.output, sp, show stack s = stackRegion s.sp 704 from rfl,
      stackRegion_slice s.sp 704 544 64 (by decide)]
    change (⟨s.sp - 256#64 + 96#64, 64⟩ : Region) = ⟨s.sp - 160#64, 64⟩
    congr 1
    bv_omega
  · unfold callImage
    rw [base]
    rfl
  · simp only [fieldRecord, callImage, base, regionSlice, modulusOffset, linked, BitVec.add_assoc]
    rfl
  · simp only [exponentRecord, callImage, base, regionSlice, exponentOffset, linked, BitVec.add_assoc]
    rfl

private theorem Entry.affineStackGrant {s t : State} {events : List InstructionObservation}
    (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (off len : Nat) (fits : off + len ≤ 704) :
    Writable t.mem (regionSlice (stack s) off len) := by
  have inside p (hp : (regionSlice (stack s) off len).Contains p) : (stack s).Contains p :=
    regionSlice_inside _ _ _ h.stackGrant.toReadable.valid fits p hp
  refine ⟨⟨regionSlice_valid _ _ _ h.stackGrant.toReadable.valid fits, ?_⟩, ?_⟩
  · intro p hp
    exact serial_readable run p 1 (h.stackGrant.toReadable.bytes p (inside p hp))
  · intro p hp
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, ← run.keeps_permissions p] using
      h.stackGrant.writes p (inside p hp)

private theorem Entry.affineImageGrant {s t : State} {events : List InstructionObservation}
    (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (off len : Nat) (fits : off + len ≤ 0x1b88) :
    Readable t.mem (regionSlice (linked s) off len) := by
  refine ⟨regionSlice_valid _ _ _ h.imageGrant.valid fits, ?_⟩
  intro p hp
  exact serial_readable run p 1 (h.imageGrant.bytes p
    (regionSlice_inside _ _ _ h.imageGrant.valid fits p hp))

theorem Entry.affinePoint {s t : State} {p : ProjectivePoint} (h : Entry s)
    (sp : t.sp = s.sp - 256#64) (accepted : returnedPoint (liftState s) t = montgomeryPoint p) :
    let u := affineState t
    (readLimbs u.mem (callInput u).base).value = (montgomeryPoint p).x ∧
    (readLimbs u.mem ((callInput u).base + 32#64)).value = (montgomeryPoint p).y ∧
    (readLimbs u.mem ((callInput u).base + 64#64)).value = (montgomeryPoint p).z := by
  have prepared := prepare_affine t
  have source : (affineState t).readReg64 .x1 = (liftState s).readReg64 .x0 := by
    rw [prepared.input, sp, h.liftRegisters.output, h.liftRegisters.stack]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [returnedPoint, LimbSlot.contents, LimbSlot.region, callInput, outputRegion,
      regionSlice, BitVec.add_zero, prepared.memory, source] using congrArg ProjectivePoint.x accepted
  · simpa only [returnedPoint, LimbSlot.contents, LimbSlot.region, callInput, outputRegion,
      regionSlice, prepared.memory, source] using congrArg ProjectivePoint.y accepted
  · simpa only [returnedPoint, LimbSlot.contents, LimbSlot.region, callInput, outputRegion,
      regionSlice, prepared.memory, source] using congrArg ProjectivePoint.z accepted

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem Entry.affineAdmission {s t : State} {events : List InstructionObservation}
    {p : ProjectivePoint} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (pc : t.pc = s.pc + 0x38#64) (sp : t.sp = s.sp - 256#64) (live : t.status = .Running)
    (accepted : returnedPoint (liftState s) t = montgomeryPoint p)
    (field : (readLimbs t.mem (regionSlice (linked s) 0x19f8 72).base).value =
      Secp256k1PointAffine.prime)
    (inverse : (t.mem.read64 ((regionSlice (linked s) 0x19f8 72).base + 32#64)).toNat =
      0xd838091dd2253531)
    (one : (readLimbs t.mem ((regionSlice (linked s) 0x19f8 72).base + 40#64)).value =
      0x1000003d1)
    (exponent : (readLimbs t.mem (regionSlice (linked s) 0x1b48 32).base).value =
      Secp256k1PointAffine.inverseExponent) :
    WrapperEntry (affineState t) := by
  let u := affineState t
  have prepared := prepare_affine t
  have regions := affine_regions pc sp
  have call := replay_affine_call pc (run.keeps_code (h.code .decompress)) live
  have both := run.append call
  have base : u.pc = s.pc + 0x1430#64 := by
    rw [show u.pc = t.pc + 0x13f8#64 from prepared.pc, pc, BitVec.add_assoc]
    rfl
  have childCode (part : Secp256k1PointAffine.ARM64.Image) :
      (Secp256k1PointAffine.ARM64.images u.pc part).CodeLoaded u.mem := by
    rw [base]
    exact both.keeps_code (h.code (.affine part))
  have stackValid := h.stackGrant.toReadable.valid
  have imageValid := h.imageGrant.valid
  have withinStack {off len : Nat} (fits : off + len ≤ 704) (addr : Word)
      (hit : (regionSlice (stack s) off len).Contains addr) : (stack s).Contains addr :=
    regionSlice_inside _ _ _ stackValid fits addr hit
  have withinImage (addr : Word) (hit : (callImage u).Contains addr) : (linked s).Contains addr :=
    regionSlice_inside _ 0x1430 0x738 imageValid (by change 0x1430 + 0x738 ≤ 0x1b88; decide) addr (regions.image ▸ hit)
  have spNat : u.sp.toNat = s.sp.toNat - 256 := by
    rw [show u.sp = t.sp from prepared.stack, sp, BitVec.toNat_sub_of_le]
    · rfl
    change 256 ≤ s.sp.toNat
    have := h.stackSize
    omega
  have spAligned : u.sp.toNat % 16 = 0 := by
    rw [show u.sp = t.sp from prepared.stack, sp]
    exact stackRegion_aligned s.sp 256 h.stackAligned (by decide) (by have := h.stackSize; omega)
  have codeBound : s.pc.toNat + 0x1b88 ≤ 2 ^ 64 := imageValid
  have x0Bound : t.sp.toNat + 96 < 2 ^ 64 := by
    have initial := s.sp.isLt
    have size := h.stackSize
    have same : t.sp.toNat = u.sp.toNat := congrArg BitVec.toNat prepared.stack.symm
    rw [same, spNat]
    omega
  have x0Aligned : (u.readReg64 .x0).toNat % 8 = 0 := by
    rw [show u.readReg64 .x0 = t.sp + 96#64 from prepared.output, BitVec.toNat_add]
    change (t.sp.toNat + 96) % (2 ^ 64) % 8 = 0
    rw [Nat.mod_eq_of_lt x0Bound, ← prepared.stack]
    change (u.sp.toNat + 96) % 8 = 0
    omega
  have x1Aligned : (u.readReg64 .x1).toNat % 8 = 0 := by
    rw [show u.readReg64 .x1 = t.sp from prepared.input, ← prepared.stack]
    change u.sp.toNat % 8 = 0
    omega
  have baseAligned : u.pc.toNat % 8 = 0 := by
    rw [base, BitVec.toNat_add]
    change (s.pc.toNat + 0x1430) % (2 ^ 64) % 8 = 0
    rw [Nat.mod_eq_of_lt (show s.pc.toNat + 0x1430 < 2 ^ 64 by omega)]
    have := h.codeAlignment
    omega
  have linkAligned : (u.readReg64 .lr).toNat % 4 = 0 := by
    rw [show u.readReg64 .lr = t.pc + 12#64 from prepared.lr, pc, BitVec.add_assoc]
    rw [show 0x38#64 + 12#64 = 0x44#64 from rfl, BitVec.toNat_add]
    change (s.pc.toNat + 0x44) % (2 ^ 64) % 4 = 0
    rw [Nat.mod_eq_of_lt (show s.pc.toNat + 0x44 < 2 ^ 64 by omega)]
    have := h.codeAlignment
    omega
  have reduced (v : Nat) : encodeMont Secp256k1LiftX.prime v < Secp256k1PointAffine.prime := by
    exact Nat.mod_lt _ Secp256k1LiftX.prime_pos
  obtain ⟨x, y, z⟩ := h.affinePoint sp accepted
  refine ⟨prepared.live.trans live, childCode .affine, childCode .exponentiate, childCode .multiply,
    regions.image.symm ▸ (h.affineImageGrant both 0x1430 0x738 (by decide)).valid,
    regions.frame.symm ▸ h.affineStackGrant both 128 320 (by decide),
    regions.point.symm ▸ (h.affineStackGrant both 448 96 (by decide)).toReadable,
    regions.result.symm ▸ h.affineStackGrant both 544 64 (by decide),
    regions.field.symm ▸ h.affineImageGrant both 0x19f8 72 (by decide),
    regions.exponent.symm ▸ h.affineImageGrant both 0x1b48 32 (by decide),
    ?_, spAligned, x0Aligned, x1Aligned, baseAligned, linkAligned, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, x.symm ▸ reduced p.x, y.symm ▸ reduced p.y, z.symm ▸ reduced p.z⟩
  · rw [spNat]
    have := h.stackSize
    omega
  · rw [regions.frame, regions.point]
    exact regionSlices_disjoint _ 128 320 448 96 stackValid (by decide) (by change 448 + 96 ≤ 704; decide)
  · rw [regions.frame, regions.result]
    exact regionSlices_disjoint _ 128 320 544 64 stackValid (by decide) (by change 544 + 64 ≤ 704; decide)
  · intro addr hit
    exact h.stackCode addr ⟨withinStack (off := 128) (len := 320) (by decide) addr (regions.frame ▸ hit.1),
      withinImage addr hit.2⟩
  · intro addr hit
    exact regionSlices_disjoint _ 448 96 544 64 stackValid (by decide) (by change 544 + 64 ≤ 704; decide) addr
      ⟨regions.point ▸ hit.2, regions.result ▸ hit.1⟩
  · intro addr hit
    exact h.stackCode addr ⟨withinStack (off := 544) (len := 64) (by decide) addr (regions.result ▸ hit.1),
      withinImage addr hit.2⟩
  · simpa only [prepared.memory, regions.field] using field
  · simpa only [prepared.memory, regions.field] using inverse
  · simpa only [prepared.memory, regions.field] using one
  · simpa only [prepared.memory, regions.exponent] using exponent

theorem Entry.affineConstants {s t : State} (h : Entry s)
    (memory : ∀ p, ¬ (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p →
      t.mem.cells p = (frameMem s 96#64).cells p)
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Secp256k1PointAffine.inverseExponent) :
    (readLimbs t.mem (s.pc + 0x19f8#64)).value = Secp256k1PointAffine.prime ∧
    (t.mem.read64 (s.pc + 0x1a18#64)).toNat = 0xd838091dd2253531 ∧
    (readLimbs t.mem (s.pc + 0x1a20#64)).value = 0x1000003d1 ∧
    (readLimbs t.mem (s.pc + 0x1b48#64)).value = Secp256k1PointAffine.inverseExponent := by
  have stable p (inside : (linked s).Contains p) : t.mem.cells p = s.mem.cells p := by
    have outside : ¬ (stack s).Contains p := fun hit => h.stackCode p ⟨hit, inside⟩
    rw [memory _ (h.liftAvoidsOutsideStack p outside), ← h.liftRegisters.memory]
    exact h.liftMemoryOutsideStack p outside
  have p := read_limbs_on h.imageGrant.valid stable 0x19f8 (by change 0x19f8 + 32 ≤ 0x1b88; decide)
  have n0 := read_word_on h.imageGrant.valid stable 0x1a18 (by change 0x1a18 + 8 ≤ 0x1b88; decide)
  have one := read_limbs_on h.imageGrant.valid stable 0x1a20 (by change 0x1a20 + 32 ≤ 0x1b88; decide)
  have exp := read_limbs_on h.imageGrant.valid stable 0x1b48 (by change 0x1b48 + 32 ≤ 0x1b88; decide)
  change readLimbs t.mem (s.pc + 0x19f8#64) = readLimbs s.mem (s.pc + 0x19f8#64) at p
  change t.mem.read64 (s.pc + 0x1a18#64) = s.mem.read64 (s.pc + 0x1a18#64) at n0
  change readLimbs t.mem (s.pc + 0x1a20#64) = readLimbs s.mem (s.pc + 0x1a20#64) at one
  change readLimbs t.mem (s.pc + 0x1b48#64) = readLimbs s.mem (s.pc + 0x1b48#64) at exp
  have p₀ : (LiftImage s).base + 0xf28#64 = s.pc + 0x19f8#64 := by
    change (s.pc + 0xad0#64) + 0xf28#64 = _
    rw [BitVec.add_assoc]
    rfl
  have n₀ : (LiftImage s).base + 0xf48#64 = s.pc + 0x1a18#64 := by
    change (s.pc + 0xad0#64) + 0xf48#64 = _
    rw [BitVec.add_assoc]
    rfl
  have one₀ : (LiftImage s).base + 0xf50#64 = s.pc + 0x1a20#64 := by
    change (s.pc + 0xad0#64) + 0xf50#64 = _
    rw [BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p, ← p₀]
    exact h.modulus
  · rw [n0, ← n₀, h.inverse]
    rfl
  · rw [one, ← one₀, h.one, Secp256k1LiftX.montgomery_one]
  · rw [exp]
    exact inverseExponent

end Discv5.Imported.Secp256k1Decompress.ARM64
