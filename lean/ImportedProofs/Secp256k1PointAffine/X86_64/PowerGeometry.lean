import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlices_disjoint
  disjoint_subsets regionSlice_valid)
open Crypto.P256.ModPow.X86_64 (stack returnSlot destination input exponentInput constants)
open Crypto.HMACSHA256 (frame_base_end)

attribute [local irreducible] powerEntry

theorem power_stack_slice {s : Cpu} (entered : PowerEntered s (powerEntry s)) :
    stack (powerEntry s) = regionSlice (callStack s) 0 176 := by
  unfold stack callStack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  unfold Crypto.HMACSHA256.stackRegion
  rw [entered.stack, BitVec.sub_sub]
  rfl

theorem power_link_slice {s : Cpu} (entered : PowerEntered s (powerEntry s)) :
    returnSlot (powerEntry s) = regionSlice (callStack s) 176 8 := by
  unfold returnSlot callStack
  rw [entered.stack, stackRegion_slice _ _ _ _ (by decide)]

theorem power_result_slice {s : Cpu} (entered : PowerEntered s (powerEntry s)) :
    destination (powerEntry s) = regionSlice (callStack s) 184 32 := by
  unfold destination callStack
  rw [entered.destination, stackRegion_slice _ _ _ _ (by decide)]

theorem power_input_slice {s : Cpu} (entered : PowerEntered s (powerEntry s)) :
    input (powerEntry s) = regionSlice (callInput s) 64 32 := by
  unfold input
  rw [entered.z]
  rfl

theorem power_table_region {s : Cpu} (entered : PowerEntered s (powerEntry s)) :
    constants (powerEntry s) = fieldRecord s := by
  unfold constants
  rw [entered.modulus]
  rfl

theorem power_exponent_region {s : Cpu} (entered : PowerEntered s (powerEntry s)) :
    exponentInput (powerEntry s) = exponentRecord s := by
  unfold exponentInput
  rw [entered.exponent]
  rfl

theorem power_stack_room {s : Cpu} {a : Authority} (wrapper : WrapperEntry s a)
    (entered : PowerEntered s (powerEntry s)) :
    176 ≤ ((powerEntry s).regs.get .rsp).toNat ∧ ((powerEntry s).regs.get .rsp).toNat % 16 = 8 := by
  have low : 128 ≤ (s.regs.get .rsp).toNat := by have := wrapper.stackSize; omega
  have endEq : (s.regs.get .rsp - 128#64).toNat + 128 = (s.regs.get .rsp).toNat :=
    frame_base_end _ _ low
  have bound := wrapper.stackSize
  have alignment := wrapper.stackAlignment
  rw [entered.stack]
  omega

open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (DataByte)

theorem WrapperEntry.entry_data {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    DataGrants a entry s := by
  apply entry_grants h.live
  · intro off fits
    let saved := regionSlice (callStack s) 256 48
    have grant := Writable.slice h.stackWrite 256 48 (by change 304 ≤ 304; decide)
    have right := checked_access (r := saved) true grant.extent grant.write off 8 fits
    have addr : saved.base = s.regs.get .rsp - 48#64 := by
      change (regionSlice (callStack s) 256 48).base = _
      rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
    rwa [addr] at right
  · intro off fits
    let one := regionSlice (callStack s) 216 32
    have grant := Writable.slice h.stackWrite 216 32 (by change 248 ≤ 304; decide)
    have right := checked_access (r := one) true grant.extent grant.write off 8 fits
    have addr : one.base = s.regs.get .rsp - 88#64 := by
      change (regionSlice (callStack s) 216 32).base = _
      rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
    rwa [addr] at right

theorem WrapperEntry.power_slot {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∀ p, DataByte ⟨true, s.regs.get .rsp - 128#64, 8⟩ p → canonical p = true ∧ a.writable p := by
  let slot := regionSlice (callStack s) 176 8
  have grant := Writable.slice h.stackWrite 176 8 (by change 184 ≤ 304; decide)
  have right := checked_access (r := slot) true grant.extent grant.write 0 8 (by change 8 ≤ 8; decide)
  have addr : slot.base = s.regs.get .rsp - 128#64 := by
    change (regionSlice (callStack s) 176 8).base = _
    rw [callStack, stackRegion_slice _ _ _ _ (by decide)]
  rwa [addr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at right

end Discv5.Imported.Secp256k1PointAffine.X86_64
