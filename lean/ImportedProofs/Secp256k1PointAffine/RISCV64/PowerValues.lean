import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerRegions

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModPow.RISCV64 (initialModulus initialInverse initialBase initialExponent initialOne configuration
  exponentInput input)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)

noncomputable def powerView (s : CPU) : CPU :=
  scopedView (Crypto.P256.ModPow.RISCV64.scopeAt (powBase s.pc) (powerEntry s)) (powerEntry s)

@[simp] theorem powerView_reg (s : CPU) (r : Crypto.RISCV64.Reg) :
    (powerView s).reg r = (powerEntry s).reg r := rfl

theorem powerView_octets (s : CPU) : OctetAgreement (powerView s) (powerEntry s) :=
  view_octets _ _

theorem powerView_scope (s : CPU) :
    Crypto.P256.ModPow.RISCV64.scopeAt (powBase s.pc) (powerView s) =
      Crypto.P256.ModPow.RISCV64.scopeAt (powBase s.pc) (powerEntry s) := rfl

theorem powerView_configuration (s : CPU) : configuration (powerView s) = configuration (powerEntry s) := rfl
theorem powerView_input (s : CPU) : input (powerView s) = input (powerEntry s) := rfl
theorem powerView_exponent (s : CPU) : exponentInput (powerView s) = exponentInput (powerEntry s) := rfl

theorem limbs_octets {m n : Crypto.RISCV64.Memory} (same : SameOctets m n) (p : Addr) :
    readLimbs m p = readLimbs n p := by
  unfold readLimbs
  simp only [same.read64]

private theorem image_cells {s : CPU} (c : WrapperEntry s) (p : Addr) (seen : (callImage s).Contains p) :
    (powerEntry s).mem.cells p = s.mem.cells p :=
  power_entry_outside c p (fun inside => c.stackCode p ⟨wrapperLocal_inside c p inside, seen⟩)

private theorem point_cells {s : CPU} (c : WrapperEntry s) (p : Addr) (seen : (callInput s).Contains p) :
    (powerEntry s).mem.cells p = s.mem.cells p :=
  power_entry_outside c p (fun inside => c.stackPoint p ⟨wrapperLocal_inside c p inside, seen⟩)

attribute [local irreducible] powerView powerEntry

theorem power_modulus {s : CPU} (c : WrapperEntry s) : initialModulus (powerView s) = prime := by
  change (readLimbs (powerView s).mem (configuration (powerView s)).base).value = prime
  rw [powerView_configuration, power_config (power_entry s), limbs_octets (powerView_octets s).memory]
  let r := regionSlice (fieldRecord s) 0 32
  have grant : r.Valid := regionSlice_valid _ _ _ c.field.extent (by change 32 ≤ 72; decide)
  have same := limbs_region (r := r) rfl grant (fun p h =>
    image_cells c p (field_inside c p (regionSlice_inside _ _ _ c.field.extent (by change 32 ≤ 72; decide) p h)))
  have b : r.base = (fieldRecord s).base := by simp [r, regionSlice]
  rw [b] at same
  rw [same, c.fieldValue]

theorem power_inverse {s : CPU} (c : WrapperEntry s) :
    initialInverse (powerView s) = 0xd838091dd2253531 := by
  change ((powerView s).mem.read64 ((configuration (powerView s)).base + 32#64)).toNat = _
  rw [powerView_configuration, power_config (power_entry s), (powerView_octets s).memory.read64]
  have same : (powerEntry s).mem.read64 ((fieldRecord s).base + 32#64) =
      s.mem.read64 ((fieldRecord s).base + 32#64) := by
    apply read64_agree
    intro i hi
    apply image_cells c
    apply field_inside c
    rw [← show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.field.extent _ (by change 32 + i < 72; omega)
  rw [same, c.n0Value]

theorem power_one {s : CPU} (c : WrapperEntry s) : initialOne (powerView s) = 0x1000003d1 := by
  change (readLimbs (powerView s).mem ((configuration (powerView s)).base + 40#64)).value = _
  rw [powerView_configuration, power_config (power_entry s), limbs_octets (powerView_octets s).memory]
  let r := regionSlice (fieldRecord s) 40 32
  have grant : r.Valid := regionSlice_valid _ _ _ c.field.extent (by change 72 ≤ 72; decide)
  have same := limbs_region (r := r) rfl grant (fun p h =>
    image_cells c p (field_inside c p (regionSlice_inside _ _ _ c.field.extent (by change 72 ≤ 72; decide) p h)))
  change readLimbs (powerEntry s).mem ((fieldRecord s).base + 40#64) =
    readLimbs s.mem ((fieldRecord s).base + 40#64) at same
  rw [same, c.montOne]

theorem power_exponent_value {s : CPU} (c : WrapperEntry s) : initialExponent (powerView s) = inverseExponent := by
  change (readLimbs (powerView s).mem (exponentInput (powerView s)).base).value = inverseExponent
  rw [powerView_exponent, power_exponent (power_entry s), limbs_octets (powerView_octets s).memory]
  rw [limbs_region rfl c.exponent.extent (fun p h => image_cells c p (exponent_inside c p h)),
    c.exponentValue]

theorem power_base_value {s : CPU} (c : WrapperEntry s) :
    initialBase (powerView s) = (readLimbs s.mem ((callInput s).base + 64#64)).value := by
  change (readLimbs (powerView s).mem (input (powerView s)).base).value = _
  rw [powerView_input, power_source (power_entry s), limbs_octets (powerView_octets s).memory]
  let r := regionSlice (callInput s) 64 32
  have grant : r.Valid := regionSlice_valid _ _ _ c.input.extent (by change 96 ≤ 96; decide)
  have same := limbs_region (r := r) rfl grant (fun p h =>
    point_cells c p (regionSlice_inside _ _ _ c.input.extent (by change 96 ≤ 96; decide) p h))
  rw [same]
  rfl

end Discv5.Imported.Secp256k1PointAffine.RISCV64
