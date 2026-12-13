import ImportedProofs.Secp256k1PointMul.ARM64.Shared
import ImportedProofs.Secp256k1PointMul.ARM64.Control

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Secp256k1PointDouble (prime)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000


def fieldModulus (base : Word) : Region := regionSlice (modulus base) 0 40

theorem add_modulus (base : Word) :
    Secp256k1PointAdd.ARM64.modulus (addBase base) = fieldModulus base := by
  unfold Secp256k1PointAdd.ARM64.modulus addBase fieldModulus regionSlice modulus
    Secp256k1PointAdd.ARM64.modulusOffset modulusOffset addOffset
  congr 1
  simp only [BitVec.add_assoc, BitVec.add_zero]
  rfl

theorem double_modulus (base : Word) :
    Secp256k1PointDouble.ARM64.modulus (doubleBase base) = fieldModulus base := by
  unfold Secp256k1PointDouble.ARM64.modulus doubleBase fieldModulus regionSlice modulus
    Secp256k1PointDouble.ARM64.modulusOffset modulusOffset doubleOffset
  congr 1
  simp only [BitVec.add_assoc, BitVec.add_zero]
  rfl

theorem double_b3 (base : Word) :
    Secp256k1PointDouble.ARM64.b3 (doubleBase base) = b3 base := by
  unfold Secp256k1PointDouble.ARM64.b3 doubleBase b3 Secp256k1PointAdd.ARM64.b3 addBase
    Secp256k1PointDouble.ARM64.b3Offset Secp256k1PointAdd.ARM64.b3Offset doubleOffset addOffset
  congr 1
  simp only [BitVec.add_assoc]
  rfl

theorem field_modulus_valid {base : Word} (inv : Invocation base) : (fieldModulus base).Valid :=
  regionSlice_valid _ 0 40 inv.modulusValid (by change 0 + 40 ≤ 72; decide)

theorem field_modulus_inside {base : Word} (inv : Invocation base) (p : Word) :
    (fieldModulus base).Contains p → (modulus base).Contains p :=
  regionSlice_inside _ 0 40 inv.modulusValid (by change 0 + 40 ≤ 72; decide) p

theorem field_modulus_aligned {base : Word} (inv : Invocation base) :
    (fieldModulus base).base.toNat % 8 = 0 := by
  simpa only [fieldModulus, regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using inv.modulusAligned

theorem modulus_active_value {base : Word} {inv : Invocation base} {s : Arm64.State} (h : Active inv s) :
    ValueAt s.mem (fieldModulus base).base = prime := by
  have address : (fieldModulus base).base = (modulus base).base := by
    simp [fieldModulus, regionSlice]
  rw [address, ← inv.modulusValue]
  have equal := value_equal (m := s.mem) (n := inv.cpu.mem) inv.modulusValid 0
    (by change 0 + 32 ≤ 72; decide) (fun p hp =>
      h.readonly p (fun writes => inv.stackModulus p ⟨writes, hp⟩))
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using equal

theorem inverse_active_value {base : Word} {inv : Invocation base} {s : Arm64.State} (h : Active inv s) :
    s.mem.read64 ((fieldModulus base).base + 32#64) = 0xd838091dd2253531 := by
  have equal : s.mem.read64 ((modulus base).base + 32#64) =
      inv.cpu.mem.read64 ((modulus base).base + 32#64) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hi := caller_region_contains_offset (modulus base) inv.modulusValid (32 + i.val) (by
      change 32 + i.val < 72
      have := i.isLt
      omega)
    exact h.readonly _ (fun writes => inv.stackModulus _ ⟨writes, hi⟩)
  simpa only [fieldModulus, regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    equal.trans inv.inverseValue

theorem b3_active_value {base : Word} {inv : Invocation base} {s : Arm64.State} (h : Active inv s) :
    ValueAt s.mem (b3 base).base = 0x1500005025 := by
  rw [← inv.b3Value]
  have equal := value_equal (m := s.mem) (n := inv.cpu.mem) inv.b3Valid 0 (by rfl)
    (fun p hp => h.readonly p (fun writes => inv.stackB3 p ⟨writes, hp⟩))
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using equal

theorem add_stack_shape {base : Word} {inv : Invocation base} {s : Arm64.State} (h : Active inv s) :
    Secp256k1PointAdd.ARM64.stack s = childStack inv.cpu 544 := by
  rw [child_stack_base _ (by decide : 544 ≤ 544)]
  unfold Secp256k1PointAdd.ARM64.stack Crypto.HMACSHA256.stackRegion
  rw [h.stackAt]
  rfl

theorem double_stack_shape {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : Active inv s) :
    Secp256k1PointDouble.ARM64.stack s = childStack inv.cpu 384 := by
  rw [child_stack_base _ (by decide : 384 ≤ 544)]
  unfold Secp256k1PointDouble.ARM64.stack Crypto.HMACSHA256.stackRegion
  rw [h.stackAt]
  rfl

theorem aligned_delta {a b : Word} (aligned : a.toNat % 4 = 0) (off : b.toNat % 4 = 0) :
    (a + b).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
  omega

theorem outside_of_distance {region : Region} {target : Word}
    (far : region.bytes ≤ (target - region.base).toNat) : ¬ region.Contains target := by
  intro point
  change region.base.toNat ≤ target.toNat ∧ target.toNat < region.base.toNat + region.bytes at point
  have delta : (target - region.base).toNat = target.toNat - region.base.toNat := by
    rw [BitVec.toNat_sub]
    omega
  rw [delta] at far
  omega

theorem add_return_outside (base : Word) (image : Addition) :
    ¬ (Secp256k1PointAdd.ARM64.codeRegion (addBase base) image).Contains (base + 0xbc#64) := by
  apply outside_of_distance
  cases image with
  | wrapper =>
    change 952 ≤ (base + 0xbc#64 - (base + 0x170#64)).toNat
    rw [show base + 0xbc#64 - (base + 0x170#64) = 0xbc#64 - 0x170#64 by bv_omega]
    decide +kernel
  | child op =>
    cases op <;>
      simp only [Secp256k1PointAdd.ARM64.codeRegion, addBase, addOffset,
        Secp256k1PointAdd.ARM64.childOffset, Secp256k1PointAdd.ARM64.childSteps, BitVec.add_assoc]
    all_goals
      rw [show ∀ x : Word, base + 0xbc#64 - (base + x) = 0xbc#64 - x from fun x => by bv_omega]
      decide +kernel

theorem double_return_outside (base : Word) (image : Doubling) :
    ¬ (Secp256k1PointDouble.ARM64.codeRegion (doubleBase base) image).Contains (base + 0xac#64) := by
  apply outside_of_distance
  cases image with
  | wrapper =>
    change 580 ≤ (base + 0xac#64 - (base + 0x530#64)).toNat
    rw [show base + 0xac#64 - (base + 0x530#64) = 0xac#64 - 0x530#64 by bv_omega]
    decide +kernel
  | child op =>
    cases op <;>
      simp only [Secp256k1PointDouble.ARM64.codeRegion, doubleBase, doubleOffset,
        Secp256k1PointDouble.ARM64.childOffset, Secp256k1PointDouble.ARM64.childSteps, BitVec.add_assoc]
    all_goals
      rw [show ∀ x : Word, base + 0xac#64 - (base + x) = 0xac#64 - x from fun x => by bv_omega]
      decide +kernel

end Discv5.Imported.Secp256k1PointMul.ARM64
