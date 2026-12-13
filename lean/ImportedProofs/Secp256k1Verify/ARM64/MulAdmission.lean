import ImportedProofs.Secp256k1Verify.ARM64.PointGeometry
import ImportedProofs.Secp256k1Verify.ARM64.PowerAdmission
import ImportedProofs.Secp256k1PointMul.ARM64.ImageGeometry

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_word_on)
open Discv5.MessageDecrypt.ARM64 (viewMemory_readable viewMemory_writable viewMemory_code
  viewMemory_scoped readable_materialized)
open Secp256k1PointMul.ARM64 (Invocation)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

attribute [local irreducible] runDecoded

inductive Product
  | generator | publicKey

def Product.site : Product → Site
  | .generator => .generatorProduct
  | .publicKey => .keyProduct

theorem Product.kind (product : Product) : product.site.child = .scalar := by
  cases product <;> rfl

theorem Product.returnFits (product : Product) : product.site.offset + 5 ≤ 0x500 := by
  cases product <;> decide

theorem Product.sourceFits (product : Product) : product.site.other + 96 ≤ 832 := by
  cases product <;> decide

theorem Product.scalarFits (product : Product) : product.site.operand + 32 ≤ 832 := by
  cases product <;> decide

theorem Product.outputFits (product : Product) : product.site.destination + 96 ≤ 832 := by
  cases product <;> decide

def mulScope (base : Word) (site : Site) (s : State) : BorrowScope :=
  Secp256k1PointMul.ARM64.scopeAt (base + BitVec.ofNat 64 pointMulOffset) (site.enter s)

structure MulAdmission (base : Word) (site : Site) (s : State) where
  call : Invocation (base + BitVec.ofNat 64 pointMulOffset)
  cpu : call.cpu = scopedState (mulScope base site s) (site.enter s)
  materialized : ∀ p, (mulScope base site s).protected p → (site.enter s).mem.isLazyFree p = false

theorem scoped_value (scope : BorrowScope) (s : State) (p : Word) :
    Secp256k1PointAdd.ARM64.ValueAt (scopedState scope s).mem p =
      Secp256k1PointAdd.ARM64.ValueAt s.mem p :=
  congrArg Crypto.P256.ModAdd.Words.value (scoped_limbs scope s p)

private theorem scoped_read64 (scope : BorrowScope) (s : State) (p : Word) :
    (scopedState scope s).mem.read64 p = s.mem.read64 p :=
  readSized_octets_eq _ _ _ .X64 false (fun _ _ => rfl)

noncomputable def Entry.mulPointAdmission {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (product : Product)
    (pc : t.pc = s.pc + BitVec.ofNat 64 product.site.argumentOffset)
    (sp : t.sp = s.sp - 928#64) (live : t.status = .Running) (frame : BodyFrame s t)
    (curve : CurveConstants s)
    (reduced : Secp256k1PointMul.ARM64.Reduced t.mem (t.sp + BitVec.ofNat 64 product.site.other))
    (point : Secp256k1PointDouble.Valid
      (Secp256k1PointMul.ARM64.pointAt t.mem (t.sp + BitVec.ofNat 64 product.site.other))) :
    MulAdmission s.pc product.site t := by
  let site := product.site
  let base := s.pc + BitVec.ofNat 64 pointMulOffset
  let u := site.enter t
  let scope := mulScope s.pc site t
  let v := scopedState scope u
  have regs := site.operands s.pc t pc
  have code i := run.keeps_code (h.code (.pointMul i))
  have taken := run.append (site.replay _ _ pc live (run.keeps_code (h.code .verify)))
  have stackR : Secp256k1PointMul.ARM64.stack u = regionSlice (stack s) 0 928 := by
    change Crypto.HMACSHA256.stackRegion u.sp 928 = _
    rw [regs.stack, sp]
    change (⟨s.sp - 928#64 - 928#64, 928⟩ : Region) = ⟨s.sp - 1856#64 + 0#64, 928⟩
    congr 1
    bv_omega
  have second : u.readReg64 .x2 = t.sp + BitVec.ofNat 64 site.other := by
    simpa only [site, product.kind] using regs.second
  have sourceR : Secp256k1PointMul.ARM64.source u = localSlot s site.other 96 := by
    unfold Secp256k1PointMul.ARM64.source
    rw [second, ← local_slot_base sp site.other 96]
    rfl
  have scalarR : Secp256k1PointMul.ARM64.scalar u = localSlot s site.operand 32 := by
    unfold Secp256k1PointMul.ARM64.scalar
    rw [regs.first, ← local_slot_base sp site.operand 32]
    rfl
  have outputR : Secp256k1PointMul.ARM64.destination u = localSlot s site.destination 96 := by
    unfold Secp256k1PointMul.ARM64.destination
    rw [regs.destination, ← local_slot_base sp site.destination 96]
    rfl
  have modR : Secp256k1PointMul.ARM64.modulus base = regionSlice (linked s) 0x1248 72 := by
    change (⟨s.pc + 0x500#64 + 0xd48#64, 72⟩ : Region) = _
    rw [BitVec.add_assoc]
    rfl
  have b3R : Secp256k1PointMul.ARM64.b3 base = regionSlice (linked s) 0x1358 32 := by
    change (⟨s.pc + 0x500#64 + 0x170#64 + 0xce8#64, 32⟩ : Region) = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have stackGrant : Writable u.mem (Secp256k1PointMul.ARM64.stack u) :=
    stackR.symm ▸ h.stackSliceWrite taken 0 928 (by decide)
  have sourceGrant : Readable u.mem (Secp256k1PointMul.ARM64.source u) := by
    rw [sourceR]
    exact h.stackSliceRead taken (928 + site.other) 96 (by have z := product.sourceFits; change 928 + site.other + 96 ≤ 1856; dsimp only [site]; omega)
  have scalarGrant : Readable u.mem (Secp256k1PointMul.ARM64.scalar u) := by
    rw [scalarR]
    exact h.stackSliceRead taken (928 + site.operand) 32 (by have z := product.scalarFits; change 928 + site.operand + 32 ≤ 1856; dsimp only [site]; omega)
  have outputGrant : Writable u.mem (Secp256k1PointMul.ARM64.destination u) := by
    rw [outputR]
    exact h.stackSliceWrite taken (928 + site.destination) 96 (by have z := product.outputFits; change 928 + site.destination + 96 ≤ 1856; dsimp only [site]; omega)
  have modulusGrant : Readable u.mem (Secp256k1PointMul.ARM64.modulus base) :=
    modR.symm ▸ h.imageSliceRead taken 0x1248 72 (by decide)
  have b3Grant : Readable u.mem (Secp256k1PointMul.ARM64.b3 base) :=
    b3R.symm ▸ h.imageSliceRead taken 0x1358 32 (by decide)
  have codeGrant i : Readable u.mem (Secp256k1PointMul.ARM64.codeRegion base i) :=
    (Mul.extent s i).symm ▸ h.imageSliceRead taken _ _ (Mul.codeEnds i)
  have protectedInput p (hp : (Secp256k1PointMul.ARM64.scalar u).Contains p ∨ (Secp256k1PointMul.ARM64.source u).Contains p) :
      scope.protected p := by
    by_cases overlaps : (Secp256k1PointMul.ARM64.destination u).Contains p
    · exact .inr (.inr overlaps)
    · exact .inl (.inr (.inr (.inr ⟨hp, overlaps⟩)))
  have stackView := viewMemory_writable (scope := scope) stackGrant (fun _ hp => .inl hp)
  have outputView := viewMemory_writable (scope := scope) outputGrant (fun _ hp => .inr hp)
  have sourceView := viewMemory_readable (scope := scope) sourceGrant (fun p hp => protectedInput p (.inr hp))
  have scalarView := viewMemory_readable (scope := scope) scalarGrant (fun p hp => protectedInput p (.inl hp))
  have modulusView := viewMemory_readable (scope := scope) modulusGrant (fun _ hp => .inl (.inr (.inl hp)))
  have b3View := viewMemory_readable (scope := scope) b3Grant (fun _ hp => .inl (.inr (.inr (.inl hp))))
  have stackInside p (hp : (Secp256k1PointMul.ARM64.stack u).Contains p) :=
    regionSlice_inside _ 0 928 h.stackGrant.toReadable.valid (by decide : 0 + 928 ≤ 1856) p (stackR ▸ hp)
  have outputInside p (hp : (Secp256k1PointMul.ARM64.destination u).Contains p) :=
    h.localSlotInside _ _ product.outputFits p (outputR ▸ hp)
  have codeInside i p (hp : (Secp256k1PointMul.ARM64.codeRegion base i).Contains p) :=
    h.sliceCodeInside _ _ (Mul.codeEnds i) p (Mul.extent s i ▸ hp)
  have modulusInside p (hp : (Secp256k1PointMul.ARM64.modulus base).Contains p) :=
    h.sliceCodeInside 0x1248 72 (by decide) p (modR ▸ hp)
  have b3Inside p (hp : (Secp256k1PointMul.ARM64.b3 base).Contains p) :=
    h.sliceCodeInside 0x1358 32 (by decide) p (b3R ▸ hp)
  have belowStack (off size : Nat) (fits : off + size ≤ 832) :
      (regionSlice (stack s) 0 928).Disjoint (localSlot s off size) :=
    regionSlices_disjoint _ 0 928 (928 + off) size h.stackGrant.toReadable.valid (by omega)
      (by change 928 + off + size ≤ 1856; omega)
  have alignment := h.localAligned sp
  have align8 : t.sp.toNat % 8 = 0 := by omega
  have localAlign (off : Nat) (small : (BitVec.ofNat 64 off).toNat % 8 = 0) :=
    aligned8_add t.sp _ align8 small
  have fieldBase : (Secp256k1PointMul.ARM64.modulus base).base = s.pc + 0x1248#64 := congrArg Region.base modR
  have b3Base : (Secp256k1PointMul.ARM64.b3 base).base = s.pc + 0x1358#64 := congrArg Region.base b3R
  let call : Invocation base := {
    cpu := v
    pc := by simpa only [site, product.kind] using regs.pc
    live := regs.status.trans live
    loaded := by
      intro i
      apply viewMemory_code (taken.keeps_code (h.code (.pointMul i)))
      intro p hp
      apply Or.inl
      apply Or.inl
      refine ⟨i, ?_⟩
      change (⟨(Secp256k1PointMul.ARM64.codeRegion base i).base, (Secp256k1PointMul.ARM64.codeRegion base i).bytes⟩ : Region).Contains p
      rw [← Secp256k1PointMul.ARM64.image_base, ← Secp256k1PointMul.ARM64.image_bytes]
      exact hp
    codeValid := fun i => (codeGrant i).valid
    stackAvailable := by
      have enough : 1856 ≤ s.sp.toNat := h.stackSize
      change 928 ≤ u.sp.toNat
      rw [regs.stack, sp, BitVec.toNat_sub_of_le (by omega : 928 ≤ s.sp.toNat)]
      change 928 ≤ s.sp.toNat - 928
      omega
    stackAligned := by
      change u.spAligned = true
      rw [Arm64.State.spAligned]
      exact beq_iff_eq.mpr (Crypto.P256.ModPow.ARM64.mask_aligned _ (regs.stack ▸ alignment))
    returnAligned := by
      change (u.readReg64 .lr).toNat % 4 = 0
      rw [regs.lr]
      have mod8 := aligned8_add s.pc (BitVec.ofNat 64 (site.offset + 4)) h.codeAlignment
        (by change (BitVec.ofNat 64 (product.site.offset + 4)).toNat % 8 = 0; cases product <;> decide)
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), mod8]
    returnOutside := by
      intro i
      change ¬ (Secp256k1PointMul.ARM64.codeRegion base i).Contains (u.readReg64 .lr)
      rw [regs.lr, Mul.extent]
      exact h.sliceReturnOutside _ _ _ (Nat.le_trans product.returnFits (Mul.codeBegins i)) (Mul.codeEnds i)
    sourceValid := sourceView.valid
    scalarValid := scalarView.valid
    outputValid := outputView.toReadable.valid
    sourceAligned := by change (u.readReg64 .x2).toNat % 8 = 0; rw [second]; apply localAlign; cases product <;> decide
    scalarAligned := by change (u.readReg64 .x1).toNat % 8 = 0; rw [regs.first]; apply localAlign; cases product <;> decide
    outputAligned := by change (u.readReg64 .x0).toNat % 8 = 0; rw [regs.destination]; apply localAlign; cases product <;> decide
    modulusValid := modulusGrant.valid
    b3Valid := b3Grant.valid
    modulusAligned := by rw [fieldBase]; exact aligned8_add _ _ h.codeAlignment (by decide)
    b3Aligned := by rw [b3Base]; exact aligned8_add _ _ h.codeAlignment (by decide)
    stackSource := by change (Secp256k1PointMul.ARM64.stack u).Disjoint (Secp256k1PointMul.ARM64.source u); rw [stackR, sourceR]; exact belowStack _ _ product.sourceFits
    stackScalar := by change (Secp256k1PointMul.ARM64.stack u).Disjoint (Secp256k1PointMul.ARM64.scalar u); rw [stackR, scalarR]; exact belowStack _ _ product.scalarFits
    stackOutput := by change (Secp256k1PointMul.ARM64.stack u).Disjoint (Secp256k1PointMul.ARM64.destination u); rw [stackR, outputR]; exact belowStack _ _ product.outputFits
    stackCode := fun i => disjoint_subsets h.stackCode stackInside (codeInside i)
    stackModulus := disjoint_subsets h.stackCode stackInside modulusInside
    stackB3 := disjoint_subsets h.stackCode stackInside b3Inside
    outputCode := fun i => disjoint_subsets h.stackCode outputInside (codeInside i)
    outputModulus := disjoint_subsets h.stackCode outputInside modulusInside
    outputB3 := disjoint_subsets h.stackCode outputInside b3Inside
    sourceRead := sourceView.bytes
    scalarRead := scalarView.bytes
    stackRead := stackView.toReadable.bytes
    stackWrite := stackView.writes
    outputWrite := outputView.writes
    modulusRead := modulusView.bytes
    b3Read := b3View.bytes
    modulusValue := by
      change Secp256k1PointAdd.ARM64.ValueAt (scopedState scope u).mem (Secp256k1PointMul.ARM64.modulus base).base = _
      rw [fieldBase, scoped_value, regs.memory]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1248 (by decide))).trans (h.fieldOriginal)
    inverseValue := by
      rw [fieldBase, scoped_read64, regs.memory, BitVec.add_assoc]
      change t.mem.read64 (s.pc + 0x1268#64) = _
      exact (read_word_on h.imageGrant.valid (h.linkedCells frame) 0x1268 (by decide : 0x1268 + 8 ≤ 0x1418)).trans
        (by simpa only [LiftImage, Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc] using h.inverse)
    oneValue := by
      change Secp256k1PointAdd.ARM64.ValueAt (scopedState scope u).mem ((Secp256k1PointMul.ARM64.modulus base).base + 40#64) = _
      rw [fieldBase, scoped_value, regs.memory, BitVec.add_assoc]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1270 (by decide))).trans (h.fieldOneOriginal)
    b3Value := by
      change Secp256k1PointAdd.ARM64.ValueAt (scopedState scope u).mem (Secp256k1PointMul.ARM64.b3 base).base = _
      rw [b3Base, scoped_value, regs.memory]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1358 (by decide))).trans curve.b3
    reduced := by
      change Secp256k1PointMul.ARM64.Reduced v.mem (u.readReg64 .x2)
      constructor
      · change Secp256k1PointAdd.ARM64.ValueAt (scopedState scope u).mem (u.readReg64 .x2) < _
        rw [scoped_value, regs.memory, second]
        exact reduced.x
      · change Secp256k1PointAdd.ARM64.ValueAt (scopedState scope u).mem (u.readReg64 .x2 + 32#64) < _
        rw [scoped_value, regs.memory, second]
        exact reduced.y
      · change Secp256k1PointAdd.ARM64.ValueAt (scopedState scope u).mem (u.readReg64 .x2 + 64#64) < _
        rw [scoped_value, regs.memory, second]
        exact reduced.z
    point := by
      change Secp256k1PointDouble.Valid (Secp256k1PointAdd.ARM64.pointAt (scopedState scope u).mem (u.readReg64 .x2))
      rw [Secp256k1PointAdd.ARM64.pointAt, scoped_value, scoped_value, scoped_value, regs.memory, second]
      exact point
    permissions := viewMemory_scoped scope u.mem }
  refine ⟨call, rfl, ?_⟩
  intro p hp
  rcases hp with (⟨i, bytes⟩ | mod | b3 | inputs) | (work | out)
  · exact readable_materialized (codeGrant i) p bytes
  · exact readable_materialized modulusGrant p mod
  · exact readable_materialized b3Grant p b3
  · exact inputs.1.elim (readable_materialized scalarGrant p) (readable_materialized sourceGrant p)
  · exact readable_materialized stackGrant.toReadable p work
  · exact readable_materialized outputGrant.toReadable p out

end Discv5.Imported.Secp256k1Verify.ARM64
