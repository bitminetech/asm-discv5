import ImportedProofs.Secp256k1Decompress.X86_64.Admission
import ImportedProofs.Secp256k1LiftX.X86_64.Functional

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1LiftX.X86_64 (Invocation linkedImage stackReserve outputRegion inputRegion returnSlot
  constantsRegion sevenRegion exponentRegion)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice Writable.slice)

set_option maxRecDepth 18000

theorem Entry.lift_stack {s : Cpu} {a : Authority} (h : Entry s a) :
    stackReserve (liftState s) = regionSlice (stack s) 0 432 := by
  unfold stackReserve
  rw [h.lift_args.stack, stack, stackRegion_slice _ _ _ _ (by decide)]
  unfold stackRegion
  rw [BitVec.sub_sub]
  rfl

theorem Entry.lift_output {s : Cpu} {a : Authority} (h : Entry s a) :
    outputRegion (liftState s) = regionSlice (stack s) 440 96 := by
  unfold outputRegion
  rw [h.lift_args.work, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem Entry.lift_slot {s : Cpu} {a : Authority} (h : Entry s a) :
    returnSlot (liftState s) = regionSlice (stack s) 432 8 := by
  unfold returnSlot
  rw [h.lift_args.stack, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem Entry.lift_input {s : Cpu} {a : Authority} (h : Entry s a) :
    inputRegion (liftState s) = input s := by
  unfold inputRegion input
  rw [h.lift_args.input]

theorem Entry.lift_image {s : Cpu} {a : Authority} (h : Entry s a) :
    linkedImage (liftState s) = regionSlice (linked s) 0xfb0 0x14e8 := by
  unfold linkedImage
  rw [h.lift_args.target]
  rfl

theorem Entry.lift_modulus_region {s : Cpu} {a : Authority} (h : Entry s a) :
    constantsRegion (liftState s) = regionSlice (linked s) 0x2308 104 := by
  unfold constantsRegion
  rw [h.lift_image]
  unfold regionSlice
  simp only [BitVec.add_assoc]
  rfl

theorem Entry.lift_seven_region {s : Cpu} {a : Authority} (h : Entry s a) :
    sevenRegion (liftState s) = regionSlice (linked s) 0x2438 32 := by
  unfold sevenRegion
  rw [h.lift_image]
  unfold regionSlice
  simp only [BitVec.add_assoc]
  rfl

theorem Entry.lift_exponent_region {s : Cpu} {a : Authority} (h : Entry s a) :
    exponentRegion (liftState s) = regionSlice (linked s) 0x2478 32 := by
  unfold exponentRegion
  rw [h.lift_image]
  unfold regionSlice
  simp only [BitVec.add_assoc]
  rfl

theorem Entry.lift_image_octet {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) (p : Val) (hit : (linked s).Contains p) :
    (liftState s).mem.read p = s.mem.read p := by
  apply h.lift_run.keeps_unwritable
  intro grant
  cases authorityScope.write p grant with
  | inl scratch => exact h.stackCode p ⟨scratch, hit⟩
  | inr destination => exact h.outputCode p ⟨destination, hit⟩

theorem Entry.lift_image_limbs {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) (off : Nat) (fits : off + 32 ≤ 0x2498) :
    readLimbs (liftState s).mem (s.rip + BitVec.ofNat 64 off) =
      readLimbs s.mem (s.rip + BitVec.ofNat 64 off) := by
  let slice := regionSlice (linked s) off 32
  exact read_limbs_of_agreement _ _ slice (regionSlice_valid _ _ _ h.image.extent fits) (by change 32 ≤ 32; decide) fun p hit =>
    h.lift_image_octet authorityScope p (regionSlice_inside _ _ _ h.image.extent fits p hit)

private theorem image_offset {s : Cpu} {a : Authority} (h : Entry s a)
    (off : Nat) (fits : off < 0x2498) :
    (s.rip + BitVec.ofNat 64 off).toNat = s.rip.toNat + off := by
  have size := h.image.extent
  change s.rip.toNat + 0x2498 ≤ 2 ^ 64 at size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 15000000 in
theorem Entry.admit_lift {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) : Invocation (liftState s) a := by
  let t := liftState s
  have area : ∀ p, (linkedImage t).Contains p → (linked s).Contains p := by
    rw [show linkedImage t = _ from h.lift_image]
    exact regionSlice_inside _ _ _ h.image.extent (by change _ ≤ 0x2498; decide)
  have scratch : ∀ p, (stackReserve t).Contains p → (stack s).Contains p := by
    rw [show stackReserve t = _ from h.lift_stack]
    exact regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide)
  have destination : ∀ p, (outputRegion t).Contains p → (stack s).Contains p := by
    rw [show outputRegion t = _ from h.lift_output]
    exact regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide)
  have calldata : ∀ p, (inputRegion t).Contains p → (input s).Contains p := by
    rw [show inputRegion t = _ from h.lift_input]
    exact fun _ hit => hit
  refine {
    live := h.lift_args.live
    code := ?_
    executable := ?_
    image := ?_
    near := ?_
    stackRead := ?_
    stackWrite := ?_
    link := ?_
    input := ?_
    outputRead := ?_
    outputWrite := ?_
    constants := ?_
    seven := ?_
    exponent := ?_
    room := ?_
    aligned := ?_
    returns := ?_
    stackInput := disjoint_subsets h.stackInput scratch calldata
    stackOutput := ?_
    stackCode := disjoint_subsets h.stackCode scratch area
    outputInput := disjoint_subsets h.stackInput destination calldata
    outputCode := disjoint_subsets h.stackCode destination area
    linkOutput := ?_
    returnOutside := ?_
    modulus := ?_
    inverse := ?_
    montOne := ?_
    montR2 := ?_
    montSeven := ?_
    sqrtExponent := ?_ }
  · intro r
    rw [show t.rip = _ from h.lift_args.target]
    exact h.lift_run.keeps_code (h.executable (.lift r)) (h.code (.lift r))
  · intro r
    rw [show t.rip = _ from h.lift_args.target]
    exact h.executable (.lift r)
  · rw [show linkedImage t = _ from h.lift_image]
    exact regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x2498; decide)
  · intro i hi
    change i < 0x14e8 at hi
    rw [show t.rip = _ from h.lift_args.target, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.near _ (by omega)
  · rw [h.lift_stack]; exact Readable.slice h.stackRead _ _ (by change _ ≤ 656; decide)
  · rw [h.lift_stack]; exact Writable.slice h.stackWrite _ _ (by change _ ≤ 656; decide)
  · rw [h.lift_slot]; exact Readable.slice h.stackRead _ _ (by change _ ≤ 656; decide)
  · rw [h.lift_input]; exact h.inputRead
  · rw [h.lift_output]; exact Readable.slice h.stackRead _ _ (by change _ ≤ 656; decide)
  · rw [h.lift_output]; exact Writable.slice h.stackWrite _ _ (by change _ ≤ 656; decide)
  · rw [h.lift_modulus_region]; exact Readable.slice h.image _ _ (by change _ ≤ 0x2498; decide)
  · rw [h.lift_seven_region]; exact Readable.slice h.image _ _ (by change _ ≤ 0x2498; decide)
  · rw [h.lift_exponent_region]; exact Readable.slice h.image _ _ (by change _ ≤ 0x2498; decide)
  · rw [show t.regs.get .rsp = _ from h.lift_args.stack]
    have distance := frame_base_end (s.regs.get .rsp) 224 (by have := h.room; omega)
    have room := h.room
    omega
  · rw [show t.regs.get .rsp = _ from h.lift_args.stack]
    have distance := frame_base_end (s.regs.get .rsp) 224 (by have := h.room; omega)
    have alignment := h.alignment
    omega
  · rw [h.lift_link]
    exact h.near 0x22 (by decide)
  · rw [h.lift_stack, h.lift_output]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 656; decide)
  · rw [h.lift_slot, h.lift_output]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 656; decide)
  · intro hit
    rw [show linkedImage t = _ from h.lift_image, h.lift_link] at hit
    have lower := hit.1
    change (s.rip + BitVec.ofNat 64 0xfb0).toNat ≤ (s.rip + BitVec.ofNat 64 0x22).toNat at lower
    rw [image_offset h _ (by decide), image_offset h _ (by decide)] at lower
    omega
  · rw [h.lift_modulus_region]
    change (readLimbs t.mem (s.rip + 0x2308#64)).value = _
    rw [h.lift_image_limbs authorityScope 0x2308 (by decide)]
    exact h.modulus
  · rw [h.lift_modulus_region]
    let slice := regionSlice (linked s) 0x2308 104
    have wordRead := read_word_of_agreement s.mem t.mem slice
      (regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x2498; decide))
      (fun p inSlice => h.lift_image_octet authorityScope p (regionSlice_inside _ _ _ h.image.extent (by change _ ≤ 0x2498; decide) p inSlice))
      32 (by change 32 + 8 ≤ 104; decide)
    exact (congrArg BitVec.toNat wordRead).trans h.inverse
  · rw [h.lift_modulus_region]
    change (readLimbs t.mem (s.rip + 0x2308#64 + 40#64)).value = _
    rw [BitVec.add_assoc]
    have equation := congrArg (·.value) (h.lift_image_limbs authorityScope 0x2330 (by decide))
    refine equation.trans ?_
    change (readLimbs s.mem (s.rip + (0x2308#64 + 40#64))).value = _
    rw [← BitVec.add_assoc]
    exact h.one
  · rw [h.lift_modulus_region]
    change (readLimbs t.mem (s.rip + 0x2308#64 + 72#64)).value = _
    rw [BitVec.add_assoc]
    have equation := congrArg (·.value) (h.lift_image_limbs authorityScope 0x2350 (by decide))
    refine equation.trans ?_
    change (readLimbs s.mem (s.rip + (0x2308#64 + 72#64))).value = _
    rw [← BitVec.add_assoc]
    exact h.r2
  · rw [h.lift_seven_region]
    change (readLimbs t.mem (s.rip + 0x2438#64)).value = _
    rw [h.lift_image_limbs authorityScope 0x2438 (by decide)]
    exact h.seven
  · rw [h.lift_exponent_region]
    change (readLimbs t.mem (s.rip + 0x2478#64)).value = _
    rw [h.lift_image_limbs authorityScope 0x2478 (by decide)]
    exact h.squareExponent

end Discv5.Imported.Secp256k1Decompress.X86_64
