import ImportedProofs.Secp256k1PointAffine.ARM64.PowerEntryMemory

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  readGrant_slice writeGrant_slice stackRegion_aligned frame_base_end disjoint_subsets)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (modulusValue inverseWord originalBase exponentInput)

private theorem readSlice {m : Arm64.Memory} {r : Region} (h : Readable m r) (off len : Nat)
    (fits : off + len ≤ r.bytes) : Readable m (regionSlice r off len) :=
  ⟨regionSlice_valid _ _ _ h.valid fits, readGrant_slice _ _ _ _ h.valid fits h.bytes⟩

private theorem writeSlice {m : Arm64.Memory} {r : Region} (h : Writable m r) (off len : Nat)
    (fits : off + len ≤ r.bytes) : Writable m (regionSlice r off len) :=
  ⟨readSlice h.toReadable off len fits, writeGrant_slice _ _ _ _ h.toReadable.valid fits h.writes⟩

private theorem addAlign (a b : Word) (n : Nat) (size : n ∣ 2 ^ 64)
    (alignedA : a.toNat % n = 0) (alignedB : b.toNat % n = 0) :
    (a + b).toNat % n = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ size, Nat.add_mod, alignedA, alignedB]
  simp

structure PowerValues (s : Arm64.State) : Prop where
  modulus : modulusValue (powerEntry s) = prime
  inverse : inverseWord (powerEntry s) = 0xd838091dd2253531
  one : (readLimbs (powerEntry s).mem ((powerEntry s).readReg64 .x3 + 40#64)).value =
    Crypto.P256.ModPow.encodeMont prime 1
  base : originalBase (powerEntry s) = (readLimbs s.mem ((callInput s).base + 64#64)).value
  exponent : exponentInput (powerEntry s) = inverseExponent

attribute [local irreducible] powerEntry entryState

theorem WrapperEntry.powerValues {s : Arm64.State} (h : WrapperEntry s) : PowerValues s := by
  have regs := power_registers s h.entryGrants
  have fieldAway : (callStack s).Disjoint (fieldRecord s) :=
    disjoint_subsets h.stackCode (fun _ hit => hit)
      (regionSlice_inside _ _ 72 h.codeValid (by change _ ≤ 0x738; decide))
  have exponentAway : (callStack s).Disjoint (exponentRecord s) :=
    disjoint_subsets h.stackCode (fun _ hit => hit)
      (regionSlice_inside _ _ 32 h.codeValid (by change _ ≤ 0x738; decide))
  have modulus : readLimbs (powerEntry s).mem (fieldRecord s).base =
      readLimbs s.mem (fieldRecord s).base := by
    simpa only [BitVec.add_zero] using
      h.power_words (fieldRecord s) 0 h.field.valid fieldAway (by change _ ≤ 72; decide)
  have exponent : readLimbs (powerEntry s).mem (exponentRecord s).base =
      readLimbs s.mem (exponentRecord s).base := by
    simpa only [BitVec.add_zero] using
      h.power_words (exponentRecord s) 0 h.exponent.valid exponentAway (by change _ ≤ 32; decide)
  have inv := h.power_word (fieldRecord s) 32 h.field.valid fieldAway (by change _ ≤ 72; decide)
  have one := h.power_words (fieldRecord s) 40 h.field.valid fieldAway (by change _ ≤ 72; decide)
  have z := h.power_words (callInput s) 64 h.point.valid h.stackPoint (by change _ ≤ 96; decide)
  constructor
  · change (readLimbs (powerEntry s).mem ((powerEntry s).readReg64 .x3)).value = _
    rw [regs.modulus]
    exact (congrArg Crypto.P256.ModAdd.Words.value modulus).trans h.fieldValue
  · change ((powerEntry s).mem.read64 ((powerEntry s).readReg64 .x3 + 32#64)).toNat = _
    rw [regs.modulus]
    exact (congrArg BitVec.toNat inv).trans h.n0Value
  · rw [regs.modulus, record_one]
    exact (congrArg Crypto.P256.ModAdd.Words.value one).trans h.montOne
  · change (readLimbs (powerEntry s).mem ((powerEntry s).readReg64 .x1)).value = _
    rw [regs.pointZ]
    exact congrArg Crypto.P256.ModAdd.Words.value z
  · change (readLimbs (powerEntry s).mem ((powerEntry s).readReg64 .x2)).value = _
    rw [regs.exponent]
    exact (congrArg Crypto.P256.ModAdd.Words.value exponent).trans h.exponentValue

theorem WrapperEntry.powerArguments {s : Arm64.State} (h : WrapperEntry s) :
    PowerArguments s.pc (powerEntry s) := by
  have g := h.powerGeometry
  have regs := power_registers s h.entryGrants
  have values := h.powerValues
  obtain ⟨_, jump⟩ := h.power_jump
  have st p (hit : (Crypto.P256.ModPow.ARM64.stack (powerEntry s)).Contains p) :
      (callStack s).Contains p :=
    regionSlice_inside _ 0 160 h.stack.toReadable.valid (by change _ ≤ 320; decide) p (g.stack ▸ hit)
  have dest p (hit : (Crypto.P256.ModPow.ARM64.destination (powerEntry s)).Contains p) :
      (callStack s).Contains p :=
    regionSlice_inside _ 160 32 h.stack.toReadable.valid (by change _ ≤ 320; decide) p (g.output ▸ hit)
  have z p (hit : (Crypto.P256.ModPow.ARM64.leftInput (powerEntry s)).Contains p) :
      (callInput s).Contains p :=
    regionSlice_inside _ 64 32 h.point.valid (by change _ ≤ 96; decide) p (g.input ▸ hit)
  have inCode p (hit : (Crypto.P256.ModPow.ARM64.wrapperCode (powBase s.pc)).Contains p) :
      (callImage s).Contains p :=
    regionSlice_inside _ _ 216 h.codeValid (by change _ ≤ 0x738; decide) p (g.wrapper ▸ hit)
  have childCode p (hit : (Crypto.P256.ModPow.ARM64.multiplierCode (powBase s.pc)).Contains p) :
      (callImage s).Contains p :=
    regionSlice_inside _ _ 872 h.codeValid (by change _ ≤ 0x738; decide) p (g.child ▸ hit)
  have table p (hit : (Crypto.P256.ModPow.ARM64.constants (powerEntry s)).Contains p) :
      (callImage s).Contains p :=
    regionSlice_inside _ _ 72 h.codeValid (by change _ ≤ 0x738; decide) p (g.table ▸ hit)
  have exp p (hit : (Crypto.P256.ModPow.ARM64.publicInput (powerEntry s)).Contains p) :
      (callImage s).Contains p :=
    regionSlice_inside _ _ 32 h.codeValid (by change _ ≤ 0x738; decide) p (g.exponent ▸ hit)
  have alignStack : (powerEntry s).sp.toNat % 16 = 0 := by
    rw [regs.stack]
    exact stackRegion_aligned s.sp 160 h.stackAligned (by decide) (by have := h.stackSize; omega)
  refine {
    pc := power_target s h.entryGrants
    alive := ?_
    code := jump.keeps_code h.power
    child := jump.keeps_code h.multiplier
    validCode := g.wrapper.symm ▸ regionSlice_valid _ _ 216 h.codeValid (by change _ ≤ 0x738; decide)
    validChild := g.child.symm ▸ regionSlice_valid _ _ 872 h.codeValid (by change _ ≤ 0x738; decide)
    stackSize := ?_
    stackAlignment := alignStack
    returnAlignment := ?_
    baseAlignment := ?_
    exponentAlignment := ?_
    tableAlignment := ?_
    outputAlignment := ?_
    stackBase := disjoint_subsets h.stackPoint st z
    stackExponent := disjoint_subsets h.stackCode st exp
    stackTable := disjoint_subsets h.stackCode st table
    stackOutput := g.stack.symm ▸ g.output.symm ▸ regionSlices_disjoint _ 0 160 160 32
      h.stack.toReadable.valid (by decide) (by change _ ≤ 320; decide)
    stackCode := disjoint_subsets h.stackCode st inCode
    stackChild := disjoint_subsets h.stackCode st childCode
    outputCode := disjoint_subsets h.stackCode dest inCode
    outputChild := disjoint_subsets h.stackCode dest childCode
    stackAccess := g.stack.symm ▸ writeSlice (h.power_write _ h.stack) 0 160 (by change _ ≤ 320; decide)
    baseAccess := g.input.symm ▸ readSlice (h.power_read _ h.point) 64 32 (by change _ ≤ 96; decide)
    expAccess := g.exponent.symm ▸ h.power_read _ h.exponent
    tableAccess := g.table.symm ▸ h.power_read _ h.field
    outputAccess := g.output.symm ▸ writeSlice (h.power_write _ h.stack) 160 32 (by change _ ≤ 320; decide)
    modulo := by rw [values.modulus, values.inverse]; exact record_inverse
    baseReduced := by rw [values.modulus, values.base]; exact h.zReduced
    tableOne := by rw [values.modulus]; exact values.one }
  · exact (power_entry_status s).trans ((entry_effect s h.entryGrants).status.trans h.live)
  · rw [regs.stack]
    have avail : 160 ≤ s.sp.toNat := by have := h.stackSize; omega
    have ending := frame_base_end s.sp 160 avail
    unfold localStack
    have total := h.stackSize
    omega
  · rw [power_link s h.entryGrants]
    exact addAlign s.pc 80#64 4 (by decide) (by have := h.baseAligned; omega) (by decide)
  · change ((powerEntry s).readReg64 .x1).toNat % 8 = 0
    rw [regs.pointZ]
    exact addAlign _ _ 8 (by decide) h.pointAligned (by decide)
  · change ((powerEntry s).readReg64 .x2).toNat % 8 = 0
    rw [regs.exponent]
    exact addAlign _ _ 8 (by decide) h.baseAligned (by decide)
  · change ((powerEntry s).readReg64 .x3).toNat % 8 = 0
    rw [regs.modulus]
    exact addAlign _ _ 8 (by decide) h.baseAligned (by decide)
  · change ((powerEntry s).readReg64 .x0).toNat % 8 = 0
    rw [regs.result]
    rw [regs.stack] at alignStack
    omega

noncomputable def WrapperEntry.prefix {s : Arm64.State} (h : WrapperEntry s) : Prefix s (scope s) :=
  Prefix.ofPowerArguments h.entryGrants h.live h.wrapper h.multiplier h.powerArguments h.loans

end Discv5.Imported.Secp256k1PointAffine.ARM64
