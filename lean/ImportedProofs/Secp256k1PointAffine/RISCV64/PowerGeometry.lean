import ImportedProofs.Secp256k1PointAffine.RISCV64.Wrapper

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice frame_base_end)
open Crypto.P256.ModPow.RISCV64 (stack destination input configuration exponentInput)

attribute [local irreducible] powerEntry

theorem power_stack {s : CPU} (e : PowerEntered s (powerEntry s)) :
    stack (powerEntry s) = regionSlice (callStack s) 0 208 := by
  unfold stack callStack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  unfold Crypto.HMACSHA256.stackRegion
  rw [e.stack, BitVec.sub_sub]
  rfl

theorem power_target {s : CPU} (e : PowerEntered s (powerEntry s)) :
    destination (powerEntry s) = regionSlice (callStack s) 208 32 := by
  unfold destination callStack
  rw [e.destination, stackRegion_slice _ _ _ _ (by decide)]

theorem power_source {s : CPU} (e : PowerEntered s (powerEntry s)) :
    input (powerEntry s) = regionSlice (callInput s) 64 32 := by
  unfold input
  rw [e.z]
  rfl

theorem power_config {s : CPU} (e : PowerEntered s (powerEntry s)) :
    configuration (powerEntry s) = fieldRecord s := by
  unfold configuration
  rw [e.modulus]
  rfl

theorem power_exponent {s : CPU} (e : PowerEntered s (powerEntry s)) :
    exponentInput (powerEntry s) = exponentRecord s := by
  unfold exponentInput
  rw [e.exponent]
  rfl

theorem power_room {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    208 ≤ ((powerEntry s).reg 2).toNat ∧ ((powerEntry s).reg 2).toNat % 16 = 0 := by
  have bound := c.stackSize
  have align := c.stackAlignment
  have reserve := frame_base_end (s.reg 2) 176 (by omega)
  rw [e.stack]
  omega

theorem power_link_aligned {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    ((powerEntry s).reg 1).toNat % 2 = 0 := by
  rw [e.link, BitVec.toNat_add]
  have align := c.codeAligned
  change (s.pc.toNat + 70) % 2 ^ 64 % 2 = 0
  omega

end Discv5.Imported.Secp256k1PointAffine.RISCV64
