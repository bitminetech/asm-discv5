import ImportedProofs.Secp256k1PublicKey.X86_64.StackLayout

set_option maxRecDepth 12000

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Region Authority BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.X86_64 (counter_frame)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Secp256k1PointMul.X86_64 (Invocation imageRegion imageBytes imageAddress
  stack link source scalar destination modulus b3 scopeAt restrict restrict_read restrict_write restrict_code
  restrict_scoped ValueAt Reduced CallEffect)
open Secp256k1PointAffine.X86_64 (AuthorityWithin)
open Secp256k1PointDouble (prime)

abbrev MulImage := Secp256k1PointMul.X86_64.Image

structure MulPool (base : Val) (s : Cpu) (a : Authority) : Prop where
  images : ∀ i, loaded (imageBytes i) (imageAddress (mulBase base) i) s
  code : ∀ i, CodeAuthority (imageBytes i) (imageAddress (mulBase base) i) a
  codeValid : ∀ i, (imageRegion (mulBase base) i).Valid
  stackCode : ∀ i, (fullStack s).Disjoint (imageRegion (mulBase base) i)
  modulusValid : (modulus (mulBase base)).Valid
  b3Valid : (b3 (mulBase base)).Valid
  modulusRead : Readable a (modulus (mulBase base))
  b3Read : Readable a (b3 (mulBase base))
  modulusAway : (fullStack s).Disjoint (modulus (mulBase base))
  b3Away : (fullStack s).Disjoint (b3 (mulBase base))
  modulusAligned : (modulus (mulBase base)).base.toNat % 8 = 0
  b3Aligned : (b3 (mulBase base)).base.toNat % 8 = 0
  modulusValue : ValueAt s.mem (modulus (mulBase base)).base = prime
  inverseValue : s.mem.readSize .q ((modulus (mulBase base)).base + 32#64) = 0xd838091dd2253531
  oneValue : ValueAt s.mem ((modulus (mulBase base)).base + 40#64) = 0x1000003d1
  b3Value : ValueAt s.mem (b3 (mulBase base)).base = 0x1500005025
  target : canonical (mulBase base) = true
  continuation : canonical (base + 0x113#64) = true

private def offset : MulImage → Nat
  | .wrapper => 0x13a0
  | .add .wrapper => 0x15a0
  | .add (.child op) => 0x15a0 + Secp256k1PointAdd.X86_64.childOffset op
  | .double .wrapper => 0x1b40
  | .double (.child op) => 0x1b40 + Secp256k1PointDouble.X86_64.childOffset op

private theorem address_offset (base : Val) (i : MulImage) :
    imageAddress (mulBase base) i = base + BitVec.ofNat 64 (offset i) := by
  cases i with
  | wrapper => rfl
  | add i =>
    cases i <;> simp only [imageAddress, offset, mulBase, mulOffset, Secp256k1PointMul.X86_64.addBase,
      Secp256k1PointMul.X86_64.addOffset, Secp256k1PointAdd.X86_64.imageAddress, BitVec.ofNat_add,
      BitVec.add_assoc] <;> bv_omega
  | double i =>
    cases i <;> simp only [imageAddress, offset, mulBase, mulOffset, Secp256k1PointMul.X86_64.doubleBase,
      Secp256k1PointMul.X86_64.doubleOffset, Secp256k1PointDouble.X86_64.imageAddress, BitVec.ofNat_add,
      BitVec.add_assoc] <;> bv_omega

set_option maxRecDepth 20000 in
private theorem offset_bounds (i : MulImage) :
    0x13a0 ≤ offset i ∧ offset i < 0x3000 ∧ Crypto.Keccak256.byteLength (imageBytes i) ≤ 0x1000 := by
  cases i with
  | wrapper => decide +kernel
  | add i =>
    cases i with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel
  | double i =>
    cases i with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

private theorem continue_outside (base : Val) (i : MulImage) : ¬(imageRegion (mulBase base) i).Contains (base + 0x113#64) := by
  obtain ⟨lo, hi, bytes⟩ := offset_bounds i
  apply Secp256k1PointMul.ARM64.outside_of_distance
  change Crypto.Keccak256.byteLength (imageBytes i) ≤
    (base + 0x113#64 - imageAddress (mulBase base) i).toNat
  rw [address_offset, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : offset i < 2 ^ 64)]
  change Crypto.Keccak256.byteLength (imageBytes i) ≤ (2 ^ 64 - offset i + 275) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem base_aligned {sp : Val} (h : sp.toNat % 16 = 8) (off : Val)
    (multiple : off.toNat % 16 = 0) : (sp - off).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  have fit := off.isLt
  omega

structure MultiplyAdmission (base : Val) (a : Authority) (s site : Cpu) where
  inv : Invocation (mulBase base)
  cpu : inv.cpu = step mulBranch site
  authority : AuthorityWithin inv.authority a
  key : Secp256k1PointMul.X86_64.scalarAt inv.cpu = scalarOf s
  generatorValue : Secp256k1PointMul.X86_64.pointAt inv.cpu.mem (source inv.cpu).base = generator

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
noncomputable def admit_multiply {base : Val} {s prepared site : Cpu} {a : Authority}
    (res : StackResources s a) (pool : MulPool base s a) (data : PreparedInputs s prepared)
    (args : Arguments prepared site 17 128 0)
    (sourceR : site.regs.get .rdx = prepared.regs.get .rsp + 32#64)
    (sp : site.regs.get .rsp = s.regs.get .rsp - 344#64)
    (effect : CallEffect (mulBase base) (base + 0x113#64) site (step mulBranch site)) :
    MultiplyAdmission base a s site := by
  let child := step mulBranch site
  let scope := scopeAt (mulBase base) child
  have entrySP : child.regs.get .rsp = s.regs.get .rsp - 352#64 := by
    rw [show child.regs.get .rsp = _ from effect.rsp, sp]
    bv_omega
  have prepSP : prepared.regs.get .rsp = s.regs.get .rsp - 344#64 := args.stack.symm.trans sp
  have srcAt : (source child).base = prepared.regs.get .rsp + 32#64 := (effect.retained .rdx (by decide)).trans sourceR
  have scalarAt : (scalar child).base = prepared.regs.get .rsp := by
    change child.regs.get .rsi = _
    rw [effect.retained .rsi (by decide), args.input]
    exact BitVec.add_zero _
  have dstAt : (destination child).base = prepared.regs.get .rsp + 128#64 :=
    (effect.retained .rdi (by decide)).trans args.dst
  have linkAt : (link child).base = child.regs.get .rsp := rfl
  have sliceStack : stack child = regionSlice (fullStack s) 0 912 := by
    unfold stack Secp256k1PointMul.X86_64.privateBytes regionSlice fullStack
    rw [entrySP]
    congr 1
    bv_omega
  have sliceLink : link child = regionSlice (fullStack s) 912 8 := by
    unfold link regionSlice fullStack
    rw [entrySP]
    congr 1
    bv_omega
  have sliceSrc : source child = regionSlice (fullStack s) 952 96 := by
    unfold source
    change (⟨(source child).base, 96⟩ : Region) = _
    rw [srcAt, prepSP]
    unfold regionSlice fullStack
    congr 1
    bv_omega
  have sliceKey : scalar child = regionSlice (fullStack s) 920 32 := by
    change (⟨(scalar child).base, 32⟩ : Region) = _
    rw [scalarAt, prepSP]
    unfold regionSlice fullStack
    congr 1
    bv_omega
  have sliceOut : destination child = regionSlice (fullStack s) 1048 96 := by
    change (⟨(destination child).base, 96⟩ : Region) = _
    rw [dstAt, prepSP]
    unfold regionSlice fullStack
    congr 1
    bv_omega
  have included {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fits : off + n ≤ 1264) : ∀ p, r.Contains p → (fullStack s).Contains p :=
    slice.symm ▸ res.inside fits
  have valid {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fits : off + n ≤ 1264) : r.Valid :=
    slice.symm ▸ regionSlice_valid _ _ _ res.valid fits
  have disjoint {r q : Region} {off n j m : Nat} (left : r = regionSlice (fullStack s) off n)
      (right : q = regionSlice (fullStack s) j m) (sep : off + n ≤ j) (fits : j + m ≤ 1264) :
      r.Disjoint q :=
    left.symm ▸ right.symm ▸ regionSlices_disjoint _ _ _ _ _ res.valid sep fits
  have sr := disjoint sliceSrc sliceOut (by decide) (by decide)
  have kr := disjoint sliceKey sliceOut (by decide) (by decide)
  have startAligned := base_aligned res.aligned (352#64) (by decide)
  have itemAligned {off : Val} (multiple : off.toNat % 8 = 0) :
      (prepared.regs.get .rsp + off).toNat % 8 = 0 := by
    rw [prepSP, BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    have stackAligned := res.aligned
    change ((2 ^ 64 - 344 + (s.regs.get .rsp).toNat) % 8 + off.toNat % 8) % 8 = 0
    omega
  have pastCall (p : Val) (outside : ¬(link child).Contains p) : child.mem.read p = prepared.mem.read p := by
    rw [show child.mem = _ from effect.memory, args.memory, ← effect.rsp]
    exact counter_frame _ _ _ _ (caller_outside_delta _ (valid sliceLink (by decide)) p outside)
  have keep (p : Val) (outside : ¬(fullStack s).Contains p) : child.mem.read p = s.mem.read p :=
    (pastCall p (fun hit => outside (included sliceLink (by decide) p hit))).trans
      (kept_initial res data outside)
  have keepPool {r : Region} (extent : r.Valid) (apart : (fullStack s).Disjoint r)
      (off : Nat) (fit : off + 32 ≤ r.bytes) :
      ValueAt child.mem (r.base + BitVec.ofNat 64 off) = ValueAt s.mem (r.base + BitVec.ofNat 64 off) := by
    simp only [valueAt_limbs]
    apply congrArg _ (limbs_agreement _ ?_)
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (fun hit => apart _ ⟨hit, caller_region_contains_offset _ extent _ (by omega)⟩)
  have keepInput {r : Region} (extent : r.Valid) (apart : (link child).Disjoint r)
      (off : Nat) (fit : off + 32 ≤ r.bytes) :
      ValueAt child.mem (r.base + BitVec.ofNat 64 off) = ValueAt prepared.mem (r.base + BitVec.ofNat 64 off) := by
    simp only [valueAt_limbs]
    apply congrArg _ (limbs_agreement _ ?_)
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pastCall _ (fun hit => apart _ ⟨hit, caller_region_contains_offset _ extent _ (by omega)⟩)
  have origin := keepInput (valid sliceSrc (by decide)) (disjoint sliceLink sliceSrc (by decide) (by decide))
  have sx := origin 0 (by change 32 ≤ 96; decide)
  have sy := origin 32 (by change 64 ≤ 96; decide)
  have sz := origin 64 (by change 96 ≤ 96; decide)
  have sk := keepInput (valid sliceKey (by decide)) (disjoint sliceLink sliceKey (by decide) (by decide)) 0
    (by change 32 ≤ 32; decide)
  simp only [BitVec.add_zero] at sx sk
  have pointed : Secp256k1PointMul.X86_64.pointAt child.mem (source child).base = generator := by
    change Secp256k1PointDouble.montgomeryPoint (ValueAt child.mem (source child).base)
      (ValueAt child.mem ((source child).base + 32#64))
      (ValueAt child.mem ((source child).base + 64#64)) = generator
    rw [sx, sy, sz, srcAt]
    exact data.point
  let inv : Invocation (mulBase base) := {
    cpu := child
    authority := restrict scope a
    pc := effect.pc
    live := effect.live
    image := by
      intro i j hit
      have member := caller_region_contains_offset _ (pool.codeValid i) j hit
      have equal := keep _ (fun h => pool.stackCode i _ ⟨h,member⟩)
      exact (congrArg UInt8.ofBitVec equal).trans (pool.images i j hit)
    codeValid := pool.codeValid
    code := fun i => restrict_code (pool.code i) (fun j hit => .inl (.inl ⟨i,
      caller_region_contains_offset _ (pool.codeValid i) j hit⟩))
    continuationCanonical := effect.returned.symm ▸ pool.continuation
    continuationOutside := fun i => effect.returned.symm ▸ continue_outside base i
    stackValid := valid sliceStack (by decide)
    linkValid := valid sliceLink (by decide)
    sourceValid := valid sliceSrc (by decide)
    scalarValid := valid sliceKey (by decide)
    destinationValid := valid sliceOut (by decide)
    modulusValid := pool.modulusValid
    b3Valid := pool.b3Valid
    aligned := entrySP.symm ▸ startAligned
    sourceAligned := srcAt.symm ▸ itemAligned (off := 32) (by decide)
    scalarAligned := by
      rw [scalarAt]
      have atZero := itemAligned (off := 0) (by decide)
      simpa only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using atZero
    destinationAligned := dstAt.symm ▸ itemAligned (off := 128) (by decide)
    modulusAligned := pool.modulusAligned
    b3Aligned := pool.b3Aligned
    stackInput := disjoint sliceStack sliceSrc (by decide) (by decide)
    stackScalar := disjoint sliceStack sliceKey (by decide) (by decide)
    stackOutput := disjoint sliceStack sliceOut (by decide) (by decide)
    stackLink := disjoint sliceStack sliceLink (by decide) (by decide)
    stackCode := fun i => disjoint_subsets (pool.stackCode i) (included sliceStack (by decide)) (fun _ h => h)
    stackModulus := disjoint_subsets pool.modulusAway (included sliceStack (by decide)) (fun _ h => h)
    stackB3 := disjoint_subsets pool.b3Away (included sliceStack (by decide)) (fun _ h => h)
    outputLink := fun p both => disjoint sliceLink sliceOut (by decide) (by decide) p both.symm
    outputCode := fun i => disjoint_subsets (pool.stackCode i) (included sliceOut (by decide)) (fun _ h => h)
    outputModulus := disjoint_subsets pool.modulusAway (included sliceOut (by decide)) (fun _ h => h)
    outputB3 := disjoint_subsets pool.b3Away (included sliceOut (by decide)) (fun _ h => h)
    inputRead := restrict_read (sliceSrc.symm ▸ res.readSlice (by decide : 952 + 96 ≤ 1264))
      (fun p hit => .inl (.inr (.inr (.inr (.inr ⟨.inl hit, fun h => sr p ⟨hit,h⟩⟩)))))
    scalarRead := restrict_read (sliceKey.symm ▸ res.readSlice (by decide : 920 + 32 ≤ 1264))
      (fun p hit => .inl (.inr (.inr (.inr (.inr ⟨.inr hit, fun h => kr p ⟨hit,h⟩⟩)))))
    stackRead := restrict_read (sliceStack.symm ▸ res.readSlice (by decide : 0 + 912 ≤ 1264))
      (fun _ hit => .inr (.inl hit))
    stackWrite := restrict_write (sliceStack.symm ▸ res.writeSlice (by decide : 0 + 912 ≤ 1264))
      (fun _ hit => .inl hit)
    linkRead := restrict_read (sliceLink.symm ▸ res.readSlice (by decide : 912 + 8 ≤ 1264))
      (fun _ hit => .inl (.inr (.inl hit)))
    outputWrite := restrict_write (sliceOut.symm ▸ res.writeSlice (by decide : 1048 + 96 ≤ 1264))
      (fun _ hit => .inr hit)
    modulusRead := restrict_read pool.modulusRead (fun _ hit => .inl (.inr (.inr (.inl hit))))
    b3Read := restrict_read pool.b3Read (fun _ hit => .inl (.inr (.inr (.inr (.inl hit)))))
    modulusValue := by
      have same := keepPool pool.modulusValid pool.modulusAway 0 (by change 32 ≤ 72; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, pool.modulusValue] using same
    inverseValue := by
      rw [← pool.inverseValue]
      apply qword_agreement
      intro j hj
      exact keep _ (fun hit => pool.modulusAway _ ⟨hit, by
        rw [← show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ pool.modulusValid _ (by change _ < 72; omega)⟩)
    oneValue := (keepPool pool.modulusValid pool.modulusAway 40 (by change 72 ≤ 72; decide)).trans pool.oneValue
    b3Value := by
      have same := keepPool pool.b3Valid pool.b3Away 0 (by change 32 ≤ 32; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, pool.b3Value] using same
    reduced := by
      constructor
      · rw [sx, srcAt]; exact data.reduced.x
      · rw [sy, srcAt]; exact data.reduced.y
      · rw [sz, srcAt]; exact data.reduced.z
    point := by rw [pointed]; exact generator_valid
    permissions := restrict_scoped scope a
  }
  refine ⟨inv, ?_, ?_, ?_, ?_⟩
  · change child = step mulBranch site
    rfl
  · change AuthorityWithin (restrict scope a) a
    exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  · change ValueAt child.mem (scalar child).base = scalarOf s
    rw [sk, scalarAt]
    exact data.scalar
  · change Secp256k1PointMul.X86_64.pointAt child.mem (source child).base = generator
    exact pointed

end Discv5.Imported.Secp256k1PublicKey.X86_64
