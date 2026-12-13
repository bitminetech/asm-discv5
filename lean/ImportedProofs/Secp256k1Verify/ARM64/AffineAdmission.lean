import ImportedProofs.Secp256k1Verify.ARM64.PointGeometry
import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperEntry

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_word_on)
open Secp256k1PointAffine.ARM64 (WrapperEntry callStack callInput callOutput callImage fieldRecord exponentRecord)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem Entry.affineAdmission {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (pc : t.pc = s.pc + 0x288#64) (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (frame : BodyFrame s t) (curve : CurveConstants s) (reduced : Secp256k1PointMul.ARM64.Reduced t.mem (t.sp + 384#64)) :
    WrapperEntry (Site.normalize.enter t) := by
  let u := Site.normalize.enter t
  have regs := Site.normalize.operands s.pc t pc
  have taken := run.append (Site.normalize.replay s.pc t pc live (run.keeps_code (h.code .verify)))
  have base : u.pc = s.pc + 0xc80#64 := regs.pc
  have stackR : callStack u = regionSlice (stack s) 608 320 := by
    unfold callStack
    rw [regs.stack, sp]
    change (⟨s.sp - 928#64 - 320#64, 320⟩ : Region) = ⟨s.sp - 1856#64 + 608#64, 320⟩
    congr 1
    bv_omega
  have inputR : callInput u = localSlot s 384 96 := by
    unfold callInput
    rw [regs.first]
    change (⟨t.sp + BitVec.ofNat 64 384, 96⟩ : Region) = _
    rw [← local_slot_base sp 384 96]
    rfl
  have outputR : callOutput u = localSlot s 480 64 := by
    unfold callOutput
    rw [regs.destination]
    change (⟨t.sp + BitVec.ofNat 64 480, 64⟩ : Region) = _
    rw [← local_slot_base sp 480 64]
    rfl
  have imageR : callImage u = regionSlice (linked s) 0xc80 0x738 := by rw [callImage, base]; rfl
  have modR : fieldRecord u = regionSlice (linked s) 0x1248 72 := by
    simp only [fieldRecord, imageR, regionSlice, Secp256k1PointAffine.ARM64.modulusOffset,
      linked, BitVec.add_assoc]
    rfl
  have expR : exponentRecord u = regionSlice (linked s) 0x1398 32 := by
    simp only [exponentRecord, imageR, regionSlice, Secp256k1PointAffine.ARM64.exponentOffset,
      linked, BitVec.add_assoc]
    rfl
  have wStack : Writable u.mem (callStack u) := stackR.symm ▸ h.stackSliceWrite taken 608 320 (by decide)
  have rInput : Readable u.mem (callInput u) := inputR.symm ▸ h.stackSliceRead taken 1312 96 (by decide)
  have wOutput : Writable u.mem (callOutput u) := outputR.symm ▸ h.stackSliceWrite taken 1408 64 (by decide)
  have rImage : Readable u.mem (callImage u) := imageR.symm ▸ h.imageSliceRead taken 0xc80 0x738 (by decide)
  have rMod : Readable u.mem (fieldRecord u) := modR.symm ▸ h.imageSliceRead taken 0x1248 72 (by decide)
  have rExp : Readable u.mem (exponentRecord u) := expR.symm ▸ h.imageSliceRead taken 0x1398 32 (by decide)
  have childCode (part : Secp256k1PointAffine.ARM64.Image) :
      (Secp256k1PointAffine.ARM64.images u.pc part).CodeLoaded u.mem := by
    rw [base]
    exact taken.keeps_code (h.code (.affine part))
  have align16 := h.localAligned sp
  have align8 : t.sp.toNat % 8 = 0 := by omega
  have localAlign (off : Nat) (small : (BitVec.ofNat 64 off).toNat % 8 = 0) :=
    aligned8_add t.sp _ align8 small
  have spNat : u.sp.toNat = s.sp.toNat - 928 := by
    have enough : 1856 ≤ s.sp.toNat := h.stackSize
    rw [regs.stack, sp, BitVec.toNat_sub_of_le (by omega : 928 ≤ s.sp.toNat)]
    rfl
  have imageInside p (inside : (callImage u).Contains p) :=
    h.sliceCodeInside 0xc80 0x738 (by decide) p (imageR ▸ inside)
  have modBase : (fieldRecord u).base = s.pc + 0x1248#64 := congrArg Region.base modR
  have expBase : (exponentRecord u).base = s.pc + 0x1398#64 := congrArg Region.base expR
  refine {
    live := regs.status.trans live
    wrapper := childCode .affine
    power := childCode .exponentiate
    multiplier := childCode .multiply
    codeValid := rImage.valid
    stack := wStack
    point := rInput
    output := wOutput
    field := rMod
    exponent := rExp
    stackSize := by rw [spNat]; have enough := h.stackSize; omega
    stackAligned := by rw [regs.stack]; exact align16
    xyAligned := by rw [regs.destination]; exact localAlign _ (by decide)
    pointAligned := by rw [regs.first]; exact localAlign _ (by decide)
    baseAligned := by rw [base]; exact aligned8_add _ _ h.codeAlignment (by decide)
    linkAligned := by
      rw [regs.lr]
      have h4 : (s.pc + 0x294#64).toNat % 4 = 0 := by
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod]
        rw [← Nat.mod_mod_of_dvd s.pc.toNat (by decide : 4 ∣ 8), h.codeAlignment]
        decide
      exact h4
    stackPoint := by
      rw [stackR, inputR]
      exact regionSlices_disjoint _ 608 320 1312 96 h.stackGrant.toReadable.valid (by decide) (by decide : 1312 + 96 ≤ 1856)
    stackOutput := by
      rw [stackR, outputR]
      exact regionSlices_disjoint _ 608 320 1408 64 h.stackGrant.toReadable.valid (by decide) (by decide : 1408 + 64 ≤ 1856)
    stackCode := fun p both => h.stackCode p
      ⟨regionSlice_inside _ 608 320 h.stackGrant.toReadable.valid (by decide : 608 + 320 ≤ 1856)
        p (stackR ▸ both.1), imageInside p both.2⟩
    outputPoint := by
      rw [outputR, inputR]
      intro p both
      exact regionSlices_disjoint _ 1312 96 1408 64 h.stackGrant.toReadable.valid
        (by decide) (by decide : 1408 + 64 ≤ 1856) p both.symm
    outputCode := fun p both => h.stackCode p
      ⟨h.localSlotInside 480 64 (by decide) p (outputR ▸ both.1), imageInside p both.2⟩
    fieldValue := by
      rw [modBase, regs.memory]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1248 (by decide))).trans (h.fieldOriginal)
    n0Value := by
      rw [modBase, regs.memory, BitVec.add_assoc]
      change (t.mem.read64 (s.pc + 0x1268#64)).toNat = _
      have compare := read_word_on h.imageGrant.valid (h.linkedCells frame) 0x1268
        (by decide : 0x1268 + 8 ≤ 0x1418)
      change t.mem.read64 (s.pc + 0x1268#64) = s.mem.read64 (s.pc + 0x1268#64) at compare
      have original := h.inverse
      change s.mem.read64 (s.pc + 0x320#64 + 0xf48#64) = _ at original
      rw [BitVec.add_assoc] at original
      rw [compare, show s.mem.read64 (s.pc + 0x1268#64) = 0xd838091dd2253531 from original]
      rfl
    montOne := by
      rw [modBase, regs.memory, BitVec.add_assoc]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1270 (by decide))).trans (h.fieldOneOriginal)
    exponentValue := by
      rw [expBase, regs.memory]
      exact (congrArg Crypto.P256.ModAdd.Words.value (h.linkedLimbs frame 0x1398 (by decide))).trans curve.exp
    xReduced := by change (readLimbs u.mem (u.readReg64 .x1)).value < _; rw [regs.first, regs.memory]; exact reduced.x
    yReduced := by change (readLimbs u.mem (u.readReg64 .x1 + 32#64)).value < _; rw [regs.first, regs.memory]; exact reduced.y
    zReduced := by change (readLimbs u.mem (u.readReg64 .x1 + 64#64)).value < _; rw [regs.first, regs.memory]; exact reduced.z }

end Discv5.Imported.Secp256k1Verify.ARM64
