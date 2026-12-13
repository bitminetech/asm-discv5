import ImportedProofs.Secp256k1PointAffine.Arithmetic
import ImportedProofs.Secp256k1PointAffine.ARM64.ProductEffect

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModMul.ARM64 (Operands)

inductive CoordinateSlot where
  | outputX | outputY | inputX | inputY | inverse | one | modulus | modulusInverse
  deriving DecidableEq


def CoordinateSlot.address (slot : CoordinateSlot) (s : Arm64.State) : Word :=
  match slot with
  | .outputX => s.readReg64 .x19
  | .outputY => s.readReg64 .x19 + 32#64
  | .inputX => s.readReg64 .x20
  | .inputY => s.readReg64 .x20 + 32#64
  | .inverse => s.sp
  | .one => s.sp + 32#64
  | .modulus => s.readReg64 .x28
  | .modulusInverse => s.readReg64 .x28 + 32#64

def CoordinateSlot.region (slot : CoordinateSlot) (s : Arm64.State) : Region :=
  ⟨slot.address s, 32⟩

def CoordinateSlot.value (slot : CoordinateSlot) (s : Arm64.State) : Nat :=
  (readLimbs s.mem (slot.address s)).value

def ProductSite.destinationSlot : ProductSite → CoordinateSlot
  | .xProduct | .xDecode => .outputX
  | .yProduct | .yDecode => .outputY

def ProductSite.leftSlot : ProductSite → CoordinateSlot
  | .xProduct => .inputX
  | .xDecode => .outputX
  | .yProduct => .inputY
  | .yDecode => .outputY

def ProductSite.rightSlot : ProductSite → CoordinateSlot
  | .xProduct | .yProduct => .inverse
  | .xDecode | .yDecode => .one

theorem ProductSite.argument_slots (site : ProductSite) (s : Arm64.State) :
    site.arguments s = (site.destinationSlot.address s, site.leftSlot.address s, site.rightSlot.address s) := by
  cases site <;> rfl

theorem ProductSite.result_layout (site : ProductSite) (s : Arm64.State) (slot : CoordinateSlot) :
    slot.address (site.result s) = slot.address s := by
  have xy : (site.result s).readReg64 .x19 = s.readReg64 .x19 :=
    site.saved s 19#5 (by decide) (by decide)
  have point : (site.result s).readReg64 .x20 = s.readReg64 .x20 :=
    site.saved s 20#5 (by decide) (by decide)
  have modulus : (site.result s).readReg64 .x28 = s.readReg64 .x28 :=
    site.saved s 28#5 (by decide) (by decide)
  cases slot <;> simp only [CoordinateSlot.address, xy, point, modulus, site.stack]

attribute [local irreducible] ProductSite.result

theorem ProductSite.slot_written (site : ProductSite) (s : Arm64.State)
    (h : Operands (site.callee s)) :
    site.destinationSlot.value (site.result s) =
      Crypto.P256.ModMul.referenceValue (CoordinateSlot.modulus.value s) (site.leftSlot.value s)
        (site.rightSlot.value s) := by
  have output := site.output s h
  rw [site.argument_slots] at output
  unfold CoordinateSlot.value
  rw [site.result_layout]
  simpa only [ProductSite.value, site.argument_slots, CoordinateSlot.address] using output

theorem ProductSite.slot_words_kept (site : ProductSite) (s : Arm64.State)
    (h : Operands (site.callee s)) (slot : CoordinateSlot)
    (destValid : (site.destinationSlot.region s).Valid)
    (slotValid : (slot.region s).Valid)
    (apart : (site.destinationSlot.region s).Disjoint (slot.region s)) :
    readLimbs (site.result s).mem (slot.address (site.result s)) = readLimbs s.mem (slot.address s) := by
  obtain ⟨words, wrote, _⟩ := site.memory_effect s h
  rw [site.argument_slots] at wrote
  have other := Crypto.P256.ModPow.ARM64.limbs_preserved s.mem
    (site.destinationSlot.region s) (slot.region s) words 0 (Nat.le_refl 32) (Nat.le_refl 32)
    destValid slotValid apart
  simp only [CoordinateSlot.region, BitVec.add_zero] at other
  rw [site.result_layout, wrote, other]

theorem ProductSite.slot_kept (site : ProductSite) (s : Arm64.State)
    (h : Operands (site.callee s)) (slot : CoordinateSlot)
    (destValid : (site.destinationSlot.region s).Valid)
    (slotValid : (slot.region s).Valid)
    (apart : (site.destinationSlot.region s).Disjoint (slot.region s)) :
    slot.value (site.result s) = slot.value s :=
  congrArg Crypto.P256.ModAdd.Words.value (site.slot_words_kept s h slot destValid slotValid apart)

end Discv5.Imported.Secp256k1PointAffine.ARM64
