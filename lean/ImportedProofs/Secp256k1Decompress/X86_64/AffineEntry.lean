import ImportedProofs.Secp256k1Decompress.X86_64.AffineCall
import ImportedProofs.Secp256k1Decompress.X86_64.SavedFrame
import ImportedProofs.Secp256k1PointAffine.X86_64.Equal

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement checked_access)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_outside_delta)
open Secp256k1LiftX (ProjectivePoint liftX montgomeryPoint prime)
open Secp256k1LiftX.X86_64 (outputPoint outputRegion)
open Secp256k1PointAffine.X86_64 (WrapperEntry callStack callReturn callOutput callInput callImage
  fieldRecord exponentRecord xValue yValue zValue Readable.slice Writable.slice)

def affineEntry (t : Cpu) : Cpu := affineState (execute dispatch t)

theorem Entry.affine_args {s t : Cpu} {a : Authority} (h : Entry s a) (ret : LiftReturned s t)
    (accepted : t.regs.get .rax = 0#64) : AffineArguments s.rip (execute dispatch t) := by
  have transit := dispatch_effect ret.pc ret.live (h.near 0xc1 (by decide))
  apply affine_arguments transit.live _ (h.near 0x1ce0 (by decide))
  rw [transit.pc, if_pos accepted]

theorem Entry.affine_start {s t : Cpu} {a : Authority} {events : List Event} (h : Entry s a)
    (ret : LiftReturned s t) (accepted : t.regs.get .rax = 0#64)
    (path : LinkedReplay (family s.rip) a s events t) :
    LinkedReplay (family s.rip) a s
      ((events ++ parentTrace dispatch t) ++ affineCallEvents (execute dispatch t)) (affineEntry t) := by
  let code := h.executable .decompress
  have transit := dispatch_effect ret.pc ret.live (h.near 0xc1 (by decide))
  have branch := dispatch_replay ret.pc ret.live (h.near 0xc1 (by decide))
    (path.keeps_code code (h.code .decompress)) ⟨code.code, code.separate⟩
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have entered := path.append branch
  have pc : (execute dispatch t).rip = s.rip + 0x2b#64 := by rw [transit.pc, if_pos accepted]
  have slot : (execute dispatch t).regs.get .rsp - 8#64 = s.regs.get .rsp - 224#64 := by
    rw [transit.regs, ret.stack]
    bv_omega
  have grants : DataGrants a prepareAffine (execute dispatch t) :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  exact entered.append (affine_prefix transit.live pc
    (entered.keeps_code code (h.code .decompress)) ⟨code.code, code.separate⟩ grants
    (by rw [slot]; exact h.child_slot))

structure AffinePointers (s t : Cpu) : Prop where
  pc : (affineEntry t).rip = s.rip + 0x1ce0#64
  stack : (affineEntry t).regs.get .rsp = s.regs.get .rsp - 224#64
  point : (affineEntry t).regs.get .rsi = s.regs.get .rsp - 216#64
  xy : (affineEntry t).regs.get .rdi = s.regs.get .rsp - 120#64
  savedOutput : (affineEntry t).regs.get .rbp = s.regs.get .rsi
  memory : (affineEntry t).mem = t.mem.writeSize .q (s.regs.get .rsp - 224#64) (s.rip + 0x38#64)
  live : (affineEntry t).ms = none

theorem Entry.affine_pointers {s t : Cpu} {a : Authority} (h : Entry s a) (ret : LiftReturned s t)
    (accepted : t.regs.get .rax = 0#64) : AffinePointers s t := by
  have dispatch := dispatch_effect ret.pc ret.live (h.near 0xc1 (by decide))
  have args := h.affine_args ret accepted
  refine ⟨args.target, ?_, ?_, ?_, ?_, ?_, args.live⟩
  · rw [affineEntry, args.stack, dispatch.regs, ret.stack]
    bv_omega
  · rw [affineEntry, args.input, dispatch.regs, ret.stack]
  · rw [affineEntry, args.output, dispatch.regs, ret.stack]
    bv_omega
  · rw [affineEntry, args.savedOutput, dispatch.regs, ret.savedOutput]
  · rw [affineEntry, args.memory, dispatch.memory, dispatch.regs, ret.stack]
    rw [show s.regs.get .rsp - 216#64 - 8#64 = s.regs.get .rsp - 224#64 by bv_omega]

structure AffineRegions (parent child : Cpu) : Prop where
  scratch : callStack child = regionSlice (stack parent) 128 304
  link : callReturn child = regionSlice (stack parent) 432 8
  point : callInput child = regionSlice (stack parent) 440 96
  xy : callOutput child = regionSlice (stack parent) 536 64
  image : callImage child = regionSlice (linked parent) 0x1ce0 0x798
  field : fieldRecord child = regionSlice (linked parent) 0x2308 72
  exponent : exponentRecord child = regionSlice (linked parent) 0x2458 32

theorem affine_regions {s t : Cpu} (ptr : AffinePointers s t) : AffineRegions s (affineEntry t) := by
  constructor
  · unfold callStack stack
    rw [ptr.stack, stackRegion_slice _ _ _ _ (by decide), stackRegion, BitVec.sub_sub]
    rfl
  · unfold callReturn stack
    rw [ptr.stack, stackRegion_slice _ _ _ _ (by decide)]
  · unfold callInput stack
    rw [ptr.point, stackRegion_slice _ _ _ _ (by decide)]
  · unfold callOutput stack
    rw [ptr.xy, stackRegion_slice _ _ _ _ (by decide)]
  · unfold callImage regionSlice linked
    rw [ptr.pc]
  · unfold fieldRecord callImage regionSlice linked
    rw [ptr.pc, BitVec.add_assoc]
    rfl
  · unfold exponentRecord callImage regionSlice linked
    rw [ptr.pc, BitVec.add_assoc]
    rfl

theorem Entry.affine_keeps {s t : Cpu} {a : Authority} (h : Entry s a) (ptr : AffinePointers s t)
    (p : Val) (away : ¬ (regionSlice (stack s) 432 8).Contains p) :
    (affineEntry t).mem.read p = t.mem.read p := by
  have words := Readable.slice h.stackRead 432 8 (by decide : 432 + 8 ≤ 656)
  have outside := caller_outside_delta (regionSlice (stack s) 432 8) words.extent p away
  have address : (regionSlice (stack s) 432 8).base = s.regs.get .rsp - 224#64 := by
    rw [stack, stackRegion_slice _ _ _ _ (by decide)]
  rw [address] at outside
  rw [ptr.memory]
  exact store64_outside _ _ _ _ outside

theorem Entry.affine_link {s t : Cpu} {a : Authority} (_ : Entry s a) (ptr : AffinePointers s t) :
    (affineEntry t).mem.readSize .q ((affineEntry t).regs.get .rsp) = s.rip + 0x38#64 := by
  rw [ptr.memory, ptr.stack, read64_write64]

set_option maxRecDepth 16000 in
theorem Entry.affine_words {s t : Cpu} {a : Authority} (h : Entry s a) (ptr : AffinePointers s t)
    (off : Nat) (fit : off + 32 ≤ 96) :
    readLimbs (affineEntry t).mem ((callInput (affineEntry t)).base + BitVec.ofNat 64 off) =
      readLimbs t.mem ((liftState s).regs.get .rdi + BitVec.ofNat 64 off) := by
  have region := (affine_regions ptr).point
  have read : Readable (callInput (affineEntry t)) a := by
    rw [region]
    exact Readable.slice h.stackRead 440 96 (by decide : 440 + 96 ≤ 656)
  have words := read_limbs_of_agreement t.mem (affineEntry t).mem
    (regionSlice (callInput (affineEntry t)) off 32)
    (regionSlice_valid _ _ _ read.extent fit) (by change 32 ≤ 32; decide)
    (fun p hit => h.affine_keeps ptr p (fun slot => by
      have point := regionSlice_inside _ _ _ read.extent fit p hit
      rw [region] at point
      exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide)
        (by change 440 + 96 ≤ 656; decide) p ⟨slot, point⟩))
  have base : (callInput (affineEntry t)).base = (liftState s).regs.get .rdi := by
    unfold callInput
    rw [ptr.point, h.lift_args.work]
  exact words.trans (congrArg (fun x => readLimbs t.mem (x + BitVec.ofNat 64 off)) base)

theorem Entry.affine_coordinates {s t : Cpu} {a : Authority} (h : Entry s a)
    (ptr : AffinePointers s t) {point : ProjectivePoint} (value : outputPoint (liftState s) t = montgomeryPoint point) :
    xValue (affineEntry t) = (montgomeryPoint point).x ∧
    yValue (affineEntry t) = (montgomeryPoint point).y ∧
    zValue (affineEntry t) = (montgomeryPoint point).z := by
  have x := congrArg (·.value) (h.affine_words ptr 0 (by decide))
  simp only [BitVec.add_zero] at x
  exact ⟨x.trans (congrArg ProjectivePoint.x value),
    (congrArg (·.value) (h.affine_words ptr 32 (by decide))).trans (congrArg ProjectivePoint.y value),
    (congrArg (·.value) (h.affine_words ptr 64 (by decide))).trans (congrArg ProjectivePoint.z value)⟩

private theorem Entry.affine_image_bytes {s t : Cpu} {a : Authority} (h : Entry s a)
    (ptr : AffinePointers s t) (ret : LiftReturned s t) (p : Val) (hit : (linked s).Contains p) :
    (affineEntry t).mem.read p = s.mem.read p := by
  have away : ¬ (stack s).Contains p := fun heap => h.stackCode p ⟨heap, hit⟩
  exact (h.affine_keeps ptr p (fun slot => away
    (regionSlice_inside _ _ _ h.stackRead.extent (by change 432 + 8 ≤ 656; decide) p slot))).trans
      (h.lift_return_outside ret p away)

private theorem Entry.affine_image_limbs {s t : Cpu} {a : Authority} (h : Entry s a)
    (ptr : AffinePointers s t) (ret : LiftReturned s t) (offset : Nat) (fits : offset + 32 ≤ 0x2498) :
    readLimbs (affineEntry t).mem (s.rip + BitVec.ofNat 64 offset) = readLimbs s.mem (s.rip + BitVec.ofNat 64 offset) :=
  read_limbs_of_agreement s.mem (affineEntry t).mem (regionSlice (linked s) offset 32)
    (regionSlice_valid _ _ _ h.image.extent fits) (by change 32 ≤ 32; decide)
    (fun p hit => h.affine_image_bytes ptr ret p (regionSlice_inside _ _ _ h.image.extent fits p hit))

attribute [local irreducible] affineEntry in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem Entry.admit_affine {s t : Cpu} {a : Authority} {events : List Event} {point : ProjectivePoint}
    (h : Entry s a) (path : LinkedReplay (family s.rip) a s events t) (ret : LiftReturned s t)
    (accepted : t.regs.get .rax = 0#64) (value : outputPoint (liftState s) t = montgomeryPoint point) :
    WrapperEntry (affineEntry t) a := by
  let u := affineEntry t
  have ptr := h.affine_pointers ret accepted
  have r := affine_regions ptr
  have run := h.affine_start ret accepted path
  have code := fun part => run.keeps_code (h.executable (.affine part)) (h.code (.affine part))
  have sp : (u.regs.get .rsp).toNat + 224 = (s.regs.get .rsp).toNat := by
    rw [show u.regs.get .rsp = _ from ptr.stack]
    exact frame_base_end _ _ (by have := h.room; omega)
  have bound := h.room
  have alignment := h.alignment
  obtain ⟨x, y, z⟩ := h.affine_coordinates ptr value
  have scratch (p : Val) (inside : (callStack u).Contains p) : (stack s).Contains p := by
    rw [r.scratch] at inside
    exact regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p inside
  have destination (p : Val) (inside : (callOutput u).Contains p) : (stack s).Contains p := by
    rw [r.xy] at inside
    exact regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 656; decide) p inside
  have image (p : Val) (inside : (callImage u).Contains p) : (linked s).Contains p := by
    rw [r.image] at inside
    exact regionSlice_inside _ _ _ h.image.extent (by change _ ≤ 0x2498; decide) p inside
  refine {
    live := ptr.live
    wrapper := ?_
    power := ?_
    multiplier := ?_
    wrapperCode := ?_
    powerCode := ?_
    multiplierCode := ?_
    imageValid := ?_
    stackRead := ?_
    stackWrite := ?_
    link := ?_
    outputRead := ?_
    outputWrite := ?_
    input := ?_
    field := ?_
    exponent := ?_
    stackSize := by change 304 ≤ (u.regs.get .rsp).toNat; omega
    stackAlignment := by change (u.regs.get .rsp).toNat % 16 = 8; omega
    linkCanonical := ?_
    stackPoint := ?_
    stackOutput := ?_
    stackCode := disjoint_subsets h.stackCode scratch image
    outputPoint := ?_
    outputCode := disjoint_subsets h.stackCode destination image
    linkOutput := ?_
    fieldValue := ?_
    n0Value := ?_
    montOne := ?_
    exponentValue := ?_
    xReduced := by change xValue u < prime; rw [x]; exact Nat.mod_lt _ Secp256k1LiftX.prime_pos
    yReduced := by change yValue u < prime; rw [y]; exact Nat.mod_lt _ Secp256k1LiftX.prime_pos
    zReduced := by change zValue u < prime; rw [z]; exact Nat.mod_lt _ Secp256k1LiftX.prime_pos
  }
  · rw [ptr.pc]; exact code .wrapper
  · rw [ptr.pc]; exact code .exponentiate
  · rw [ptr.pc]; exact code .multiply
  · rw [ptr.pc]; exact h.executable (.affine .wrapper)
  · rw [ptr.pc]; exact h.executable (.affine .exponentiate)
  · rw [ptr.pc]; exact h.executable (.affine .multiply)
  · rw [r.image]; exact regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x2498; decide)
  · rw [r.scratch]; exact Readable.slice h.stackRead _ _ (by change _ ≤ 656; decide)
  · rw [r.scratch]; exact Writable.slice h.stackWrite _ _ (by change _ ≤ 656; decide)
  · rw [r.link]; exact Readable.slice h.stackRead _ _ (by change _ ≤ 656; decide)
  · rw [r.xy]; exact Readable.slice h.stackRead _ _ (by change _ ≤ 656; decide)
  · rw [r.xy]; exact Writable.slice h.stackWrite _ _ (by change _ ≤ 656; decide)
  · rw [r.point]; exact Readable.slice h.stackRead _ _ (by change _ ≤ 656; decide)
  · rw [r.field]; exact Readable.slice h.image _ _ (by change _ ≤ 0x2498; decide)
  · rw [r.exponent]; exact Readable.slice h.image _ _ (by change _ ≤ 0x2498; decide)
  · rw [h.affine_link ptr]; exact h.near 0x38 (by decide)
  · rw [r.scratch, r.point]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 656; decide)
  · rw [r.scratch, r.xy]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 656; decide)
  · rw [r.xy, r.point]; intro p hit
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 656; decide) p ⟨hit.2, hit.1⟩
  · rw [r.link, r.xy]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change _ ≤ 656; decide)
  · rw [r.field]
    exact (congrArg (·.value) (h.affine_image_limbs ptr ret 0x2308 (by decide))).trans h.modulus
  · rw [r.field]
    have word := read_word_of_agreement s.mem u.mem (linked s) h.image.extent
      (h.affine_image_bytes ptr ret) 0x2328 (by change _ ≤ 0x2498; decide)
    change (u.mem.readSize .q (s.rip + 0x2308#64 + 32#64)).toNat = _
    rw [BitVec.add_assoc]
    refine (congrArg BitVec.toNat word).trans ?_
    change (s.mem.readSize .q (s.rip + (0x2308#64 + 32#64))).toNat = _
    rw [← BitVec.add_assoc]
    exact h.inverse
  · rw [r.field]
    change (readLimbs u.mem (s.rip + 0x2308#64 + 40#64)).value = _
    rw [BitVec.add_assoc]
    refine (congrArg (·.value) (h.affine_image_limbs ptr ret 0x2330 (by decide))).trans ?_
    change (readLimbs s.mem (s.rip + (0x2308#64 + 40#64))).value = _
    rw [← BitVec.add_assoc]
    exact h.one.trans Secp256k1LiftX.montgomery_one
  · rw [r.exponent]
    exact (congrArg (·.value) (h.affine_image_limbs ptr ret 0x2458 (by decide))).trans h.inverseExponent

end Discv5.Imported.Secp256k1Decompress.X86_64
