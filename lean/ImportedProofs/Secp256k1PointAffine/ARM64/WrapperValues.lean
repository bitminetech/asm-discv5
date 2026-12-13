import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperSuffix

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (modulusValue originalBase exponentInput)
open Discv5.MessageDecrypt.ARM64 (viewMemory)

structure SuffixValues (s t : Arm64.State) : Prop where
  x : CoordinateSlot.inputX.value t = (readLimbs s.mem (callInput s).base).value
  y : CoordinateSlot.inputY.value t = (readLimbs s.mem ((callInput s).base + 32#64)).value
  inverse : CoordinateSlot.inverse.value t =
    Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem ((callInput s).base + 64#64)).value inverseExponent
  one : CoordinateSlot.one.value t = 1
  modulus : CoordinateSlot.modulus.value t = prime
  inverseWord : (readLimbs t.mem (CoordinateSlot.modulusInverse.address t)).low = 0xd838091dd2253531

attribute [local irreducible] powerEntry entryState

private theorem WrapperEntry.sourceWords {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) (r : Region) (off : Nat)
    (valid : r.Valid) (fits : off + 32 ≤ r.bytes) (apart : (callStack s).Disjoint r)
    (owned : ∀ p, r.Contains p → (scope s).protected p) :
    readLimbs first.out.mem (r.base + BitVec.ofNat 64 off) =
      readLimbs s.mem (r.base + BitVec.ofNat 64 off) := by
  have fieldAway := disjoint_subsets apart h.powerStackInside (regionSlice_inside _ _ _ valid fits)
  exact (h.afterPower_words first r off valid fits owned fieldAway).trans
    (h.power_words r off valid apart fits)

private theorem WrapperEntry.oneValue {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) : CoordinateSlot.one.value first.out = 1 := by
  have stack := h.stack.toReadable.valid
  have oneValid : (oneRegion s).Valid := by
    rw [one_slice]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ stack (by change _ ≤ 320; decide)
  have apart : (regionSlice (callStack s) 0 192).Disjoint (regionSlice (oneRegion s) 0 32) := by
    have separate : (regionSlice (callStack s) 0 192).Disjoint (oneRegion s) := by
      rw [one_slice]
      exact regionSlices_disjoint _ 0 192 192 32 stack (by decide) (by change _ ≤ 320; decide)
    exact disjoint_subsets separate (fun _ hit => hit)
      (regionSlice_inside _ _ _ oneValid (by change _ ≤ 32; decide))
  have kept := h.afterPower_words first (oneRegion s) 0 oneValid (by change _ ≤ 32; decide)
    (fun p hit => .inr (.inl (h.oneInside p hit))) apart
  have address : CoordinateSlot.one.address first.out = oneAddress s := by
    unfold CoordinateSlot.address oneAddress
    rw [first.registers.stack]
  unfold CoordinateSlot.value
  rw [address]
  have same : readLimbs first.out.mem (oneAddress s) = readLimbs (powerEntry s).mem (oneAddress s) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using kept
  rw [same, power_entry_memory, entry_materializes_one s h.entryGrants]
  decide

private theorem view_modulus (base : Word) (s : Arm64.State) :
    modulusValue (powerView base s) = modulusValue s := rfl
private theorem view_input (base : Word) (s : Arm64.State) :
    originalBase (powerView base s) = originalBase s := rfl
private theorem view_exponent (base : Word) (s : Arm64.State) :
    exponentInput (powerView base s) = exponentInput s := rfl

theorem WrapperEntry.suffixValues {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) : SuffixValues s first.out := by
  have regs := first.registers
  have inWord (off : Nat) (fit : off + 32 ≤ 96) := h.sourceWords first (callInput s) off h.point.valid fit
    h.stackPoint (fun _ hit => .inl (.inl hit))
  have fieldApart := disjoint_subsets h.stackCode (fun _ hit => hit) h.fieldInside
  have fieldWord (off : Nat) (fit : off + 32 ≤ 72) := h.sourceWords first (fieldRecord s) off h.field.valid fit
    fieldApart (fun p hit => .inl (.inr (h.fieldInside p hit)))
  have pv := h.powerValues
  constructor
  · unfold CoordinateSlot.value CoordinateSlot.address
    rw [regs.point]
    have words : readLimbs first.out.mem (callInput s).base = readLimbs s.mem (callInput s).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inWord 0 (by decide)
    exact congrArg Crypto.P256.ModAdd.Words.value words
  · unfold CoordinateSlot.value CoordinateSlot.address
    rw [regs.point]
    exact congrArg Crypto.P256.ModAdd.Words.value (inWord 32 (by decide))
  · apply first.inverse_value
    · rw [h.prefix.admitted, view_modulus]
      exact pv.modulus
    · rw [h.prefix.admitted, view_input]
      exact pv.base
    · rw [h.prefix.admitted, view_exponent]
      exact pv.exponent
  · exact h.oneValue first
  · unfold CoordinateSlot.value CoordinateSlot.address
    rw [regs.table]
    have words : readLimbs first.out.mem (fieldRecord s).base = readLimbs s.mem (fieldRecord s).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using fieldWord 0 (by decide)
    exact (congrArg Crypto.P256.ModAdd.Words.value words).trans h.fieldValue
  · unfold CoordinateSlot.address
    rw [regs.table]
    have words : readLimbs first.out.mem ((fieldRecord s).base + 32#64) =
        readLimbs s.mem ((fieldRecord s).base + 32#64) := fieldWord 32 (by decide)
    change (readLimbs first.out.mem ((fieldRecord s).base + 32#64)).low = _
    rw [words]
    exact BitVec.eq_of_toNat_eq h.n0Value

theorem WrapperEntry.productAccess {s : Arm64.State} (h : WrapperEntry s)
    (first : PrefixReplay h.prefix) : ProductAccess first.out := by
  have value := h.suffixValues first
  obtain ⟨x, y⟩ := h.afterOutputBlocks first
  refine ⟨h.afterReadBlock first, x, y, value.modulus, value.inverseWord, ?_, ?_⟩
  · rw [value.inverse]
    exact inverse_result_reduced _
  · rw [value.one]
    decide

end Discv5.Imported.Secp256k1PointAffine.ARM64
