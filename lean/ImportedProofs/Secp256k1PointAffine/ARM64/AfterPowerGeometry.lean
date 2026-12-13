import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperPower
import ImportedProofs.Secp256k1PointAffine.ARM64.SuffixGrants

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  disjoint_subsets stackRegion_slice)

def CoordinateSlot.entryRegion (slot : CoordinateSlot) (s : Arm64.State) : Region :=
  match slot with
  | .outputX => regionSlice (callOutput s) 0 32
  | .outputY => regionSlice (callOutput s) 32 32
  | .inputX => regionSlice (callInput s) 0 32
  | .inputY => regionSlice (callInput s) 32 32
  | .inverse => regionSlice (callStack s) 160 32
  | .one => regionSlice (callStack s) 192 32
  | .modulus => regionSlice (fieldRecord s) 0 32
  | .modulusInverse => regionSlice (fieldRecord s) 32 32

theorem AfterPowerRegisters.region {s t : Arm64.State} (h : AfterPowerRegisters s t)
    (slot : CoordinateSlot) : slot.region t = slot.entryRegion s := by
  cases slot <;>
    simp only [CoordinateSlot.region, CoordinateSlot.address, CoordinateSlot.entryRegion, h.stack,
      h.xy, h.point, h.table]
  · simp [callOutput, regionSlice]
  · rfl
  · simp [callInput, regionSlice]
  · rfl
  · unfold callStack
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · exact one_slice s
  · simp [fieldRecord, callImage, regionSlice]
  · rfl

theorem WrapperEntry.outputGeometry {s t : Arm64.State} (h : WrapperEntry s)
    (regs : AfterPowerRegisters s t) : OutputGeometry t := by
  have outputValid := h.output.toReadable.valid
  have pointValid := h.point.valid
  have stackValid := h.stack.toReadable.valid
  have fieldValid := h.field.valid
  have across {a b : Region} (apart : a.Disjoint b) (va : a.Valid) (vb : b.Valid)
      (i j : Nat) (ia : i + 32 ≤ a.bytes) (jb : j + 32 ≤ b.bytes) :
      (regionSlice a i 32).Disjoint (regionSlice b j 32) :=
    disjoint_subsets apart (regionSlice_inside _ _ _ va ia) (regionSlice_inside _ _ _ vb jb)
  have outField : (callOutput s).Disjoint (fieldRecord s) :=
    disjoint_subsets h.outputCode (fun _ hit => hit)
      (regionSlice_inside _ _ _ h.codeValid (by change _ ≤ 0x738; decide))
  constructor
  · intro slot
    rw [regs.region]
    cases slot <;> simp only [CoordinateSlot.entryRegion]
    · exact regionSlice_valid _ _ _ outputValid (by change _ ≤ 64; decide)
    · exact regionSlice_valid _ _ _ outputValid (by change _ ≤ 64; decide)
    · exact regionSlice_valid _ _ _ pointValid (by change _ ≤ 96; decide)
    · exact regionSlice_valid _ _ _ pointValid (by change _ ≤ 96; decide)
    · exact regionSlice_valid _ _ _ stackValid (by change _ ≤ 320; decide)
    · exact regionSlice_valid _ _ _ stackValid (by change _ ≤ 320; decide)
    · exact regionSlice_valid _ _ _ fieldValid (by change _ ≤ 72; decide)
    · exact regionSlice_valid _ _ _ fieldValid (by change _ ≤ 72; decide)
  · have apart (outputSlot : CoordinateSlot) (i : Nat)
        (address : outputSlot.entryRegion s = regionSlice (callOutput s) i 32)
        (bound : i + 32 ≤ 64)
        (otherOutput : ∀ slot, (slot = .outputX ∨ slot = .outputY) → slot ≠ outputSlot →
          (outputSlot.entryRegion s).Disjoint (slot.entryRegion s)) :
        ∀ slot, slot ≠ outputSlot →
          (outputSlot.entryRegion s).Disjoint (slot.entryRegion s) := by
      intro slot neq
      cases slot
      · exact otherOutput .outputX (Or.inl rfl) neq
      · exact otherOutput .outputY (Or.inr rfl) neq
      · rw [address]
        exact across h.outputPoint outputValid pointValid i 0 bound (by change _ ≤ 96; decide)
      · rw [address]
        exact across h.outputPoint outputValid pointValid i 32 bound (by change _ ≤ 96; decide)
      · rw [address]
        exact across (fun p hit => h.stackOutput p ⟨hit.2, hit.1⟩) outputValid stackValid i 160 bound (by change _ ≤ 320; decide)
      · rw [address]
        exact across (fun p hit => h.stackOutput p ⟨hit.2, hit.1⟩) outputValid stackValid i 192 bound (by change _ ≤ 320; decide)
      · rw [address]
        exact across outField outputValid fieldValid i 0 bound (by change _ ≤ 72; decide)
      · rw [address]
        exact across outField outputValid fieldValid i 32 bound (by change _ ≤ 72; decide)
    have xy : (CoordinateSlot.outputX.entryRegion s).Disjoint (CoordinateSlot.outputY.entryRegion s) :=
      regionSlices_disjoint _ 0 32 32 32 outputValid (by decide) (by change _ ≤ 64; decide)
    have x : ∀ slot : CoordinateSlot, slot ≠ .outputX →
        (CoordinateSlot.outputX.entryRegion s).Disjoint (slot.entryRegion s) := by
      apply apart .outputX 0 rfl (by decide)
      intro slot hit neq
      rcases hit with rfl | rfl
      · exact (neq rfl).elim
      · exact xy
    have y : ∀ slot : CoordinateSlot, slot ≠ .outputY →
        (CoordinateSlot.outputY.entryRegion s).Disjoint (slot.entryRegion s) := by
      apply apart .outputY 32 rfl (by decide)
      intro slot hit neq
      rcases hit with rfl | rfl
      · exact fun p hit => xy p ⟨hit.2, hit.1⟩
      · exact (neq rfl).elim
    intro site slot neq
    rw [regs.region, regs.region]
    cases site
    · exact x slot neq
    · exact x slot neq
    · exact y slot neq
    · exact y slot neq

end Discv5.Imported.Secp256k1PointAffine.ARM64
