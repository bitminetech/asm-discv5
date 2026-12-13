import ImportedProofs.Secp256k1Verify.ARM64.MulReplay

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
open Secp256k1PointAdd.ARM64 (Invocation source destination b3 codeRegion pointAt ValueAt)
open Secp256k1PointDouble (Valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def sumScope (base : Word) (s : State) : BorrowScope :=
  Secp256k1PointAdd.ARM64.scopeAt (base + 0x670#64) (Site.sum.enter s)

structure SumAdmission (base : Word) (s : State) where
  call : Invocation (base + 0x670#64)
  cpu : call.cpu = scopedState (sumScope base s) (Site.sum.enter s)
  materialized : ∀ p, (sumScope base s).protected p → (Site.sum.enter s).mem.isLazyFree p = false

def sumInputOffset : Secp256k1PointAdd.ARM64.Input → Nat
  | .first => 192
  | .second => 288

theorem sum_input_fits (side : Secp256k1PointAdd.ARM64.Input) : sumInputOffset side + 96 ≤ 832 := by cases side <;> decide

noncomputable def Entry.sumAdmission {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (pc : t.pc = s.pc + 0x278#64) (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (frame : BodyFrame s t) (curve : CurveConstants s)
    (reduced : ∀ i, Secp256k1PointMul.ARM64.Reduced t.mem (t.sp + BitVec.ofNat 64 (sumInputOffset i)))
    (point : ∀ i, Valid (pointAt t.mem (t.sp + BitVec.ofNat 64 (sumInputOffset i)))) :
    SumAdmission s.pc t := by
  let base := s.pc + 0x670#64
  let u := Site.sum.enter t
  let scope := sumScope s.pc t
  let v := scopedState scope u
  have regs := Site.sum.operands s.pc t pc
  have taken := run.append (Site.sum.replay s.pc t pc live (run.keeps_code (h.code .verify)))
  have stackR : Secp256k1PointAdd.ARM64.stack u = regionSlice (stack s) 384 544 := by
    unfold Secp256k1PointAdd.ARM64.stack
    rw [regs.stack, sp]
    change (⟨s.sp - 928#64 - 544#64, 544⟩ : Region) = ⟨s.sp - 1856#64 + 384#64, 544⟩
    congr 1
    bv_omega
  have inputPtr (i : Secp256k1PointAdd.ARM64.Input) : u.readReg64 i.register = t.sp + BitVec.ofNat 64 (sumInputOffset i) := by
    cases i
    · exact regs.first
    · exact regs.second
  have inputR (i : Secp256k1PointAdd.ARM64.Input) : source u i = localSlot s (sumInputOffset i) 96 := by
    unfold source
    rw [inputPtr, ← local_slot_base sp (sumInputOffset i) 96]
    rfl
  have outputR : destination u = localSlot s 384 96 := by
    unfold destination
    rw [regs.destination]
    change (⟨t.sp + BitVec.ofNat 64 384, 96⟩ : Region) = _
    rw [← local_slot_base sp 384 96]
    rfl
  have modR : Secp256k1PointAdd.ARM64.modulus base = regionSlice (linked s) 0x1248 40 := by
    change (⟨s.pc + 0x670#64 + 0xbd8#64, 40⟩ : Region) = _
    rw [BitVec.add_assoc]
    rfl
  have b3R : b3 base = regionSlice (linked s) 0x1358 32 := by
    change (⟨s.pc + 0x670#64 + 0xce8#64, 32⟩ : Region) = _
    rw [BitVec.add_assoc]
    rfl
  have extent (i : Secp256k1PointAdd.ARM64.Image) : codeRegion base i =
      regionSlice (linked s) (Mul.codeOffset (.add i)) (Mul.codeSize (.add i)) := by
    change codeRegion (s.pc + 0x670#64) i = _
    have eq : s.pc + 0x670#64 = (s.pc + 0x500#64) + 0x170#64 := by rw [BitVec.add_assoc]; rfl
    rw [eq]
    exact Mul.extent s (.add i)
  have stackGrant : Writable u.mem (Secp256k1PointAdd.ARM64.stack u) :=
    stackR.symm ▸ h.stackSliceWrite taken 384 544 (by decide)
  have inputGrant (i : Secp256k1PointAdd.ARM64.Input) : Readable u.mem (source u i) := by
    rw [inputR]
    exact h.stackSliceRead taken (928 + sumInputOffset i) 96 (by cases i <;> decide)
  have outputGrant : Writable u.mem (destination u) :=
    outputR.symm ▸ h.stackSliceWrite taken 1312 96 (by decide)
  have modulusGrant : Readable u.mem (Secp256k1PointAdd.ARM64.modulus base) :=
    modR.symm ▸ h.imageSliceRead taken 0x1248 40 (by decide)
  have b3Grant : Readable u.mem (b3 base) :=
    b3R.symm ▸ h.imageSliceRead taken 0x1358 32 (by decide)
  have codeGrant i : Readable u.mem (codeRegion base i) :=
    (extent i).symm ▸ h.imageSliceRead taken _ _ (Mul.codeEnds (.add i))
  have protectedInput i p (hp : (source u i).Contains p) : scope.protected p := by
    by_cases overlaps : (destination u).Contains p
    · exact .inr (.inr overlaps)
    · exact .inl (.inr (.inr (.inr ⟨⟨i, hp⟩, overlaps⟩)))
  have stackView := viewMemory_writable (scope := scope) stackGrant (fun _ hp => .inl hp)
  have outputView := viewMemory_writable (scope := scope) outputGrant (fun _ hp => .inr hp)
  have inputView i := viewMemory_readable (scope := scope) (inputGrant i) (protectedInput i)
  have modulusView := viewMemory_readable (scope := scope) modulusGrant (fun _ hp => .inl (.inr (.inl hp)))
  have b3View := viewMemory_readable (scope := scope) b3Grant (fun _ hp => .inl (.inr (.inr (.inl hp))))
  have stackInside p (hp : (Secp256k1PointAdd.ARM64.stack u).Contains p) :=
    regionSlice_inside _ 384 544 h.stackGrant.toReadable.valid (by decide : 384 + 544 ≤ 1856) p (stackR ▸ hp)
  have outputInside p (hp : (destination u).Contains p) :=
    h.localSlotInside 384 96 (by decide) p (outputR ▸ hp)
  have codeInside i p (hp : (codeRegion base i).Contains p) :=
    h.sliceCodeInside _ _ (Mul.codeEnds (.add i)) p (extent i ▸ hp)
  have modulusInside p (hp : (Secp256k1PointAdd.ARM64.modulus base).Contains p) :=
    h.sliceCodeInside 0x1248 40 (by decide) p (modR ▸ hp)
  have b3Inside p (hp : (b3 base).Contains p) :=
    h.sliceCodeInside 0x1358 32 (by decide) p (b3R ▸ hp)
  have belowStack (off : Nat) (fits : off + 96 ≤ 832) :
      (regionSlice (stack s) 384 544).Disjoint (localSlot s off 96) :=
    regionSlices_disjoint _ 384 544 (928 + off) 96 h.stackGrant.toReadable.valid (by omega)
      (by change 928 + off + 96 ≤ 1856; omega)
  have align16 := h.localAligned sp
  have align8 : t.sp.toNat % 8 = 0 := by omega
  have alignedAt (off : Nat) (small : (BitVec.ofNat 64 off).toNat % 8 = 0) :=
    aligned8_add t.sp _ align8 small
  have fieldBase : (Secp256k1PointAdd.ARM64.modulus base).base = s.pc + 0x1248#64 := congrArg Region.base modR
  have b3Base : (b3 base).base = s.pc + 0x1358#64 := congrArg Region.base b3R
  have sameInput (i : Secp256k1PointAdd.ARM64.Input) (delta : Word) :
      ValueAt v.mem ((source v i).base + delta) =
        ValueAt t.mem (t.sp + BitVec.ofNat 64 (sumInputOffset i) + delta) := by
    change ValueAt (scopedState scope u).mem (u.readReg64 i.register + delta) = _
    rw [scoped_value, regs.memory, inputPtr]
  have sameX (i : Secp256k1PointAdd.ARM64.Input) :
      ValueAt v.mem (source v i).base = ValueAt t.mem (t.sp + BitVec.ofNat 64 (sumInputOffset i)) := by
    simpa only [BitVec.add_zero] using sameInput i 0#64
  let call : Invocation base := {
    cpu := v
    pc := regs.pc
    live := regs.status.trans live
    loaded := by
      intro i
      apply viewMemory_code (taken.keeps_code (h.code (.pointAdd i)))
      intro p hp
      refine .inl (.inl ⟨i, ?_⟩)
      change (⟨(codeRegion base i).base, (codeRegion base i).bytes⟩ : Region).Contains p
      rw [← Secp256k1PointAdd.ARM64.image_base, ← Secp256k1PointAdd.ARM64.image_bytes]
      exact hp
    codeValid := fun i => (codeGrant i).valid
    stackValid := stackView.toReadable.valid
    inputValid := fun i => (inputView i).valid
    outputValid := outputView.toReadable.valid
    modulusValid := modulusGrant.valid
    b3Valid := b3Grant.valid
    aligned := by
      change u.spAligned = true
      rw [Arm64.State.spAligned]
      exact beq_iff_eq.mpr (Crypto.P256.ModPow.ARM64.mask_aligned _ (regs.stack ▸ align16))
    returnAligned := by
      change (u.readReg64 .lr).toNat % 4 = 0
      rw [regs.lr]
      have mod8 := aligned8_add s.pc 0x288#64 h.codeAlignment (by decide)
      change (s.pc + 0x288#64).toNat % 4 = 0
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), mod8]
    inputAligned := by intro i; change (u.readReg64 i.register).toNat % 8 = 0; rw [inputPtr]; apply alignedAt; cases i <;> decide
    outputAligned := by change (u.readReg64 .x0).toNat % 8 = 0; rw [regs.destination]; exact alignedAt _ (by decide)
    modulusAligned := by rw [fieldBase]; exact aligned8_add _ _ h.codeAlignment (by decide)
    b3Aligned := by rw [b3Base]; exact aligned8_add _ _ h.codeAlignment (by decide)
    returnOutside := by
      intro i
      change ¬ (codeRegion base i).Contains (u.readReg64 .lr)
      rw [regs.lr, extent]
      exact h.sliceReturnOutside _ _ _ (Nat.le_trans (by decide : 0x289 ≤ 0x500) (Mul.codeBegins (.add i))) (Mul.codeEnds (.add i))
    compatible := by
      intro i
      right
      change (destination u).Disjoint (source u i)
      rw [inputR, outputR]
      have apart := regionSlices_disjoint (stack s) (928 + sumInputOffset i) 96 1312 96 h.stackGrant.toReadable.valid
        (by cases i <;> decide) (by decide : 1312 + 96 ≤ 1856)
      exact fun p both => apart p both.symm
    stackInput := by intro i; change (Secp256k1PointAdd.ARM64.stack u).Disjoint (source u i); rw [stackR, inputR]; exact belowStack _ (sum_input_fits i)
    stackOutput := by change (Secp256k1PointAdd.ARM64.stack u).Disjoint (destination u); rw [stackR, outputR]; exact belowStack _ (by decide)
    stackCode := fun i => disjoint_subsets h.stackCode stackInside (codeInside i)
    stackModulus := disjoint_subsets h.stackCode stackInside modulusInside
    stackB3 := disjoint_subsets h.stackCode stackInside b3Inside
    outputCode := fun i => disjoint_subsets h.stackCode outputInside (codeInside i)
    outputModulus := disjoint_subsets h.stackCode outputInside modulusInside
    outputB3 := disjoint_subsets h.stackCode outputInside b3Inside
    inputRead := fun i => (inputView i).bytes
    stackRead := stackView.toReadable.bytes
    stackWrite := stackView.writes
    outputWrite := outputView.writes
    modulusRead := modulusView.bytes
    b3Read := b3View.bytes
    modulusValue := by
      change ValueAt (scopedState scope u).mem (Secp256k1PointAdd.ARM64.modulus base).base = _
      rw [fieldBase, scoped_value, regs.memory]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1248 (by decide))).trans (h.fieldOriginal)
    inverseValue := by
      have eq (p : Word) : (scopedState scope u).mem.read64 p = u.mem.read64 p :=
        readSized_octets_eq _ _ _ .X64 false (fun _ _ => rfl)
      change (scopedState scope u).mem.read64 ((Secp256k1PointAdd.ARM64.modulus base).base + 32#64) = _
      rw [fieldBase, eq, regs.memory, BitVec.add_assoc]
      change t.mem.read64 (s.pc + 0x1268#64) = _
      exact (read_word_on h.imageGrant.valid (h.linkedCells frame) 0x1268 (by decide : 0x1268 + 8 ≤ 0x1418)).trans
        (by simpa only [LiftImage, Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc] using h.inverse)
    b3Value := by
      change ValueAt (scopedState scope u).mem (b3 base).base = _
      rw [b3Base, scoped_value, regs.memory]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1358 (by decide))).trans curve.b3
    xReduced := fun i => lt_of_eq_of_lt (sameX i) (reduced i).x
    yReduced := fun i => lt_of_eq_of_lt (sameInput i 32#64) (reduced i).y
    zReduced := fun i => lt_of_eq_of_lt (sameInput i 64#64) (reduced i).z
    point := by
      intro i
      unfold pointAt
      rw [sameX, sameInput, sameInput]
      exact point i
    permissions := viewMemory_scoped scope u.mem }
  refine ⟨call, rfl, ?_⟩
  intro p hp
  rcases hp with (⟨i, bytes⟩ | mod | b3 | ⟨⟨i, bytes⟩, _⟩) | (work | out)
  · exact readable_materialized (codeGrant i) p bytes
  · exact readable_materialized modulusGrant p mod
  · exact readable_materialized b3Grant p b3
  · exact readable_materialized (inputGrant i) p bytes
  · exact readable_materialized stackGrant.toReadable p work
  · exact readable_materialized outputGrant.toReadable p out

end Discv5.Imported.Secp256k1Verify.ARM64
