import ImportedProofs.Secp256k1PointAffine.RISCV64.MemoryGrants

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModPow.RISCV64 (stack destination input configuration exponentInput)
open Crypto.Keccak256 (byteLength)

def PowerSite := Crypto.P256.ModPow.RISCV64.Image

def imageAtPower : PowerSite → Image
  | .power => .exponentiate
  | .multiply => .multiply

private def imageOffset : PowerSite → Nat
  | .power => exponentiateOffset
  | .multiply => multiplyOffset

theorem power_code_region (s : CPU) (r : PowerSite) :
    Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r = codeRegion s.pc (imageAtPower r) := by
  cases r <;> rfl

private theorem power_code_slice (s : CPU) (r : PowerSite) :
    Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r =
      regionSlice (callImage s) (imageOffset r) (codeRegion s.pc (imageAtPower r)).bytes := by
  cases r
  · rfl
  · rw [power_code_region]
    change Region.mk ((familyAt s.pc).address .multiply) _ = Region.mk (mulBase s.pc) _
    rw [multiply_address]
    rfl

private theorem code_fits (s : CPU) (r : PowerSite) :
    imageOffset r + (codeRegion s.pc (imageAtPower r)).bytes ≤ 0x918 := by
  cases r
  · change imageOffset .power + (codeRegion 0 .exponentiate).bytes ≤ 0x918
    decide +kernel
  · change imageOffset .multiply + (codeRegion 0 .multiply).bytes ≤ 0x918
    decide +kernel

theorem code_inside {s : CPU} (c : WrapperEntry s) (r : PowerSite) (p : Addr)
    (hit : (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).Contains p) :
    (callImage s).Contains p := by
  rw [power_code_slice] at hit
  exact regionSlice_inside _ _ _ c.imageValid (code_fits s r) p hit

theorem power_code_valid {s : CPU} (c : WrapperEntry s) (r : PowerSite) :
    (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).Valid := by
  rw [power_code_slice]
  exact regionSlice_valid _ _ _ c.imageValid (code_fits s r)

theorem power_stack_inside {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    ∀ p, (stack (powerEntry s)).Contains p → (callStack s).Contains p := by
  rw [power_stack e]
  exact regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 384; decide)

theorem power_target_inside {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    ∀ p, (destination (powerEntry s)).Contains p → (callStack s).Contains p := by
  rw [power_target e]
  exact regionSlice_inside _ _ _ c.stackRead.extent (by change 240 ≤ 384; decide)

theorem power_source_inside {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    ∀ p, (input (powerEntry s)).Contains p → (callInput s).Contains p := by
  rw [power_source e]
  exact regionSlice_inside _ _ _ c.input.extent (by change 96 ≤ 96; decide)

theorem field_inside {s : CPU} (c : WrapperEntry s) :
    ∀ p, (fieldRecord s).Contains p → (callImage s).Contains p :=
  regionSlice_inside _ _ _ c.imageValid (by change 0x7a8 + 72 ≤ 0x918; decide)

theorem exponent_inside {s : CPU} (c : WrapperEntry s) :
    ∀ p, (exponentRecord s).Contains p → (callImage s).Contains p :=
  regionSlice_inside _ _ _ c.imageValid (by change 0x8f8 + 32 ≤ 0x918; decide)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
