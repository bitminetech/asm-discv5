import ImportedProofs.Secp256k1Verify.ARM64.Power
import ImportedProofs.Secp256k1Verify.ARM64.MemoryGrants

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (BorrowScope Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion stackRegion_slice)
open Crypto.P256.ModPow.ARM64 (Invocation imageAt wrapperCode multiplierCode leftInput publicInput constants
  destination modulusValue inverseWord originalBase scopeAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Discv5.MessageDecrypt.ARM64 (viewMemory_scoped viewMemory_readable viewMemory_writable
  viewMemory_code readable_materialized)
open Secp256k1LiftX.ARM64 (powAddress)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

theorem order_power_image (base : Word) :
    images base (.lift (.arithmetic .pow)) = imageAt (base + 0xd40#64) .exponentiate := by
  change imageAt (powAddress (base + 0x320#64)) .exponentiate = _
  rw [order_pow_address]

structure OrderPowerAdmission (base : Word) (s : State) where
  call : Invocation (base + 0xd40#64)
  cpu : call.cpu = scopedState (orderPowerScope base s) (Site.inverse.enter s)
  stable : ∀ p, (orderPowerScope base s).protected p → (Site.inverse.enter s).mem.isLazyFree p = false

private theorem scoped_word (scope : BorrowScope) (s : State) (p : Word) :
    (scopedState scope s).mem.read64 p = s.mem.read64 p :=
  readSized_octets_eq _ _ _ .X64 false (fun _ _ => rfl)

noncomputable def Entry.powerAdmission {s t : State} {events : List InstructionObservation}
    (h : Entry s) (path : LinkedExecution (images s.pc) s events t)
    (pc : t.pc = s.pc + 0x1cc#64) (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (table : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset) (frame : BodyFrame s t)
    (reduced : (readLimbs t.mem (t.sp + 736#64)).value < order) : OrderPowerAdmission s.pc t := by
  let base := s.pc + 0xd40#64
  let u := Site.inverse.enter t
  let scope := orderPowerScope s.pc t
  let v := scopedState scope u
  have atSite : t.pc = s.pc + BitVec.ofNat 64 Site.inverse.argumentOffset := pc
  have regs := Site.inverse.operands s.pc t atSite
  have frameR : Crypto.P256.ModPow.ARM64.stack u = regionSlice (stack s) 768 160 := by
    change stackRegion u.sp 160 = _
    rw [regs.stack, sp, regionSlice]
    change (⟨s.sp - 928#64 - 160#64, 160⟩ : Region) = ⟨s.sp - 1856#64 + 768#64, 160⟩
    congr 1
    bv_omega
  have inputR : leftInput u = localSlot s 736 32 := by
    have a := local_slot_base sp 736 32
    symm
    rw [show localSlot s 736 32 = ⟨(localSlot s 736 32).base, 32⟩ from rfl, a]
    exact congrArg (fun b => Region.mk b 32) regs.first.symm
  have outR : destination u = localSlot s 640 32 := by
    have a := local_slot_base sp 640 32
    symm
    rw [show localSlot s 640 32 = ⟨(localSlot s 640 32).base, 32⟩ from rfl, a]
    exact congrArg (fun b => Region.mk b 32) regs.destination.symm
  have exponentR : publicInput u = regionSlice (linked s) inverseExponentOffset 32 := by
    unfold publicInput
    rw [regs.second]
    rfl
  have tableR : constants u = regionSlice (linked s) orderRecordOffset 72 := by
    unfold constants
    rw [regs.modulus, table]
    rfl
  have codeR : wrapperCode base = regionSlice (linked s) 0xd40 216 := rfl
  have childR : multiplierCode base = regionSlice (linked s) 0xe20 872 := by
    change (⟨(s.pc + 0xd40#64) + 0xe0#64, 872⟩ : Region) = _
    rw [BitVec.add_assoc]
    rfl
  have enter := Site.inverse.replay s.pc t atSite live (path.keeps_code (h.code .verify))
  have taken := path.append enter
  have nativeCode : (imageAt base .exponentiate).CodeLoaded u.mem :=
    order_power_image s.pc ▸ taken.keeps_code (h.code (.lift (.arithmetic .pow)))
  have nativeMul : (imageAt base .multiply).CodeLoaded u.mem := by
    have read := taken.keeps_code (h.code orderMul)
    rw [order_mul_image] at read
    change (Crypto.P256.ModMul.ARM64.program ((s.pc + 0xd40#64) + 0xe0#64)).CodeLoaded u.mem
    rw [BitVec.add_assoc]
    exact read
  have inGrant : Readable u.mem (leftInput u) :=
    inputR.symm ▸ h.stackSliceRead taken 1664 32 (by decide)
  have outGrant : Writable u.mem (destination u) :=
    outR.symm ▸ h.stackSliceWrite taken 1568 32 (by decide)
  have frameGrant : Writable u.mem (Crypto.P256.ModPow.ARM64.stack u) :=
    frameR.symm ▸ h.stackSliceWrite taken 768 160 (by decide)
  have expGrant : Readable u.mem (publicInput u) :=
    exponentR.symm ▸ h.imageSliceRead taken inverseExponentOffset 32 (by decide)
  have tableGrant : Readable u.mem (constants u) :=
    tableR.symm ▸ h.imageSliceRead taken orderRecordOffset 72 (by decide)
  have codeGrant : Readable u.mem (wrapperCode base) :=
    codeR.symm ▸ h.imageSliceRead taken 0xd40 216 (by decide)
  have childGrant : Readable u.mem (multiplierCode base) :=
    childR.symm ▸ h.imageSliceRead taken 0xe20 872 (by decide)
  have stackSlice (off size : Nat) (fits : off + size ≤ 1856) :=
    regionSlice_inside (stack s) off size h.stackGrant.toReadable.valid fits
  have imageSlice (off size : Nat) (fits : off + size ≤ 0x1418) :=
    regionSlice_inside (linked s) off size h.imageGrant.valid fits
  have stackInside p (hp : (Crypto.P256.ModPow.ARM64.stack u).Contains p) :=
    stackSlice 768 160 (by decide) p (frameR ▸ hp)
  have outInside p (hp : (destination u).Contains p) :=
    h.localSlotInside 640 32 (by decide) p (outR ▸ hp)
  have expInside p (hp : (publicInput u).Contains p) := imageSlice _ 32 (by decide) p (exponentR ▸ hp)
  have tableInside p (hp : (constants u).Contains p) := imageSlice _ 72 (by decide) p (tableR ▸ hp)
  have codeInside p (hp : (wrapperCode base).Contains p) := imageSlice 0xd40 216 (by decide) p (codeR ▸ hp)
  have childInside p (hp : (multiplierCode base).Contains p) := imageSlice 0xe20 872 (by decide) p (childR ▸ hp)
  have protect p (hp : (leftInput u).Contains p ∨ (publicInput u).Contains p ∨ (constants u).Contains p) :
      scope.protected p := by
    by_cases overlap : (destination u).Contains p
    · exact .inr (.inr overlap)
    · exact .inl (.inr (.inr ⟨hp, overlap⟩))
  have frameView := viewMemory_writable (scope := scope) frameGrant (fun _ hp => .inl hp)
  have outView := viewMemory_writable (scope := scope) outGrant (fun _ hp => .inr hp)
  have inView := viewMemory_readable (scope := scope) inGrant (fun p hp => protect p (.inl hp))
  have expView := viewMemory_readable (scope := scope) expGrant (fun p hp => protect p (.inr (.inl hp)))
  have tableView := viewMemory_readable (scope := scope) tableGrant (fun p hp => protect p (.inr (.inr hp)))
  have aligned : t.sp.toNat % 16 = 0 := h.localAligned sp
  have align8 : t.sp.toNat % 8 = 0 := by omega
  have baseAlign8 : s.pc.toNat % 8 = 0 := h.codeAlignment
  have knownOrder : (readLimbs t.mem (s.pc + BitVec.ofNat 64 orderRecordOffset)).value = order := h.orderAt frame
  have wordInv : (t.mem.read64 (s.pc + BitVec.ofNat 64 (orderRecordOffset + 32))).toNat = montgomeryWord :=
    h.inverseAt frame
  have modAddr : u.readReg64 .x3 = s.pc + BitVec.ofNat 64 orderRecordOffset := regs.modulus.trans table
  have mod : modulusValue v = order := by
    change (readLimbs (scopedState scope u).mem (u.readReg64 .x3)).value = order
    rw [scoped_limbs, regs.memory, modAddr]
    exact knownOrder
  have iword : inverseWord v = montgomeryWord := by
    change ((scopedState scope u).mem.read64 (u.readReg64 .x3 + 32#64)).toNat = _
    rw [scoped_word, regs.memory, modAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact wordInv
  have input : originalBase v < modulusValue v := by
    rw [mod]
    change (readLimbs (scopedState scope u).mem (u.readReg64 .x1)).value < order
    rw [scoped_limbs, regs.memory, regs.first]
    exact reduced
  have one : (readLimbs v.mem (v.readReg64 .x3 + 40#64)).value = Crypto.P256.ModPow.encodeMont (modulusValue v) 1 := by
    rw [mod]
    change (readLimbs (scopedState scope u).mem (u.readReg64 .x3 + 40#64)).value = _
    rw [scoped_limbs, regs.memory, modAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg Crypto.P256.ModAdd.Words.value
      (read_limbs_on h.imageGrant.valid (h.linkedCells frame) (orderRecordOffset + 40)
        (by decide : orderRecordOffset + 40 + 32 ≤ 0x1418))).trans h.orderOne
  let call : Invocation base := {
    cpu := v
    pc := regs.pc
    alive := regs.status.trans live
    code := by apply viewMemory_code nativeCode; exact fun _ hp => .inl (.inl hp)
    child := by apply viewMemory_code nativeMul; exact fun _ hp => .inl (.inr (.inl hp))
    validCode := codeGrant.valid
    validChild := childGrant.valid
    stackSize := by
      change 160 ≤ u.sp.toNat
      have le : 928 ≤ s.sp.toNat := by
        have enough : 1856 ≤ s.sp.toNat := h.stackSize
        omega
      rw [regs.stack, sp, BitVec.toNat_sub_of_le (by exact le)]
      have enough : 1856 ≤ s.sp.toNat := h.stackSize
      change 160 ≤ s.sp.toNat - 928
      omega
    stackAlignment := by change u.sp.toNat % 16 = 0; rw [regs.stack]; exact aligned
    returnAlignment := by
      change (u.readReg64 .lr).toNat % 4 = 0
      rw [regs.lr]
      change (s.pc + 0x1e0#64).toNat % 4 = 0
      have alignedReturn := aligned8_add s.pc 0x1e0#64 baseAlign8 (by decide)
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), alignedReturn]
    baseAlignment := by change (u.readReg64 .x1).toNat % 8 = 0; rw [regs.first]; exact aligned8_add _ _ align8 (by decide)
    exponentAlignment := by
      change (u.readReg64 .x2).toNat % 8 = 0
      rw [regs.second]
      exact aligned8_add _ _ baseAlign8 (by decide)
    tableAlignment := by change (u.readReg64 .x3).toNat % 8 = 0; rw [modAddr]; exact aligned8_add _ _ baseAlign8 (by decide)
    outputAlignment := by change (u.readReg64 .x0).toNat % 8 = 0; rw [regs.destination]; exact aligned8_add _ _ align8 (by decide)
    baseValid := inView.valid
    exponentValid := expView.valid
    tableValid := tableView.valid
    outputValid := outView.toReadable.valid
    stackBase := by
      change (Crypto.P256.ModPow.ARM64.stack u).Disjoint (leftInput u)
      rw [frameR, inputR]
      exact regionSlices_disjoint _ 768 160 1664 32 h.stackGrant.toReadable.valid (by decide) (by decide : 1664 + 32 ≤ 1856)
    stackExponent := disjoint_subsets h.stackCode stackInside expInside
    stackTable := disjoint_subsets h.stackCode stackInside tableInside
    stackOutput := by
      change (Crypto.P256.ModPow.ARM64.stack u).Disjoint (destination u)
      rw [frameR, outR]
      exact regionSlices_disjoint _ 768 160 1568 32 h.stackGrant.toReadable.valid (by decide) (by decide : 1568 + 32 ≤ 1856)
    stackCode := disjoint_subsets h.stackCode stackInside codeInside
    stackChild := disjoint_subsets h.stackCode stackInside childInside
    outputCode := disjoint_subsets h.stackCode outInside codeInside
    outputChild := disjoint_subsets h.stackCode outInside childInside
    stackRead := frameView.toReadable.bytes
    stackWrite := frameView.writes
    baseRead := inView.bytes
    expRead := expView.bytes
    tableRead := tableView.bytes
    outputWrite := outView.writes
    modulo := by rw [mod, iword]; exact modulus_record
    baseReduced := input
    tableOne := one
    permissions := viewMemory_scoped scope u.mem }
  refine ⟨call, rfl, ?_⟩
  intro p protectedByte
  rcases protectedByte with shared | privateByte
  · rcases shared with code | child | tied
    · exact readable_materialized codeGrant p code
    · exact readable_materialized childGrant p child
    · rcases tied.1 with i | e | m
      · exact readable_materialized inGrant p i
      · exact readable_materialized expGrant p e
      · exact readable_materialized tableGrant p m
  · rcases privateByte with frame | dest
    · exact readable_materialized frameGrant.toReadable p frame
    · exact readable_materialized outGrant.toReadable p dest

end Discv5.Imported.Secp256k1Verify.ARM64
