import ImportedProofs.Secp256k1Decompress.ARM64.Serial
import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenEntry

namespace Discv5.Imported.Secp256k1Decompress.ARM64

set_option maxHeartbeats 6000000

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_code viewMemory_readable viewMemory_writable
  viewMemory_scoped viewMemory_refines readable_materialized)

def scope (s : State) : BorrowScope where
  shared p := (input s).Contains p ∨ (linked s).Contains p
  exclusive p := (stack s).Contains p ∨ (output s).Contains p

noncomputable def view (s : State) : State := s.setMem (viewMemory (scope s) s.mem)

def codeOffset : Routine → Nat
  | .decompress => 0
  | .lift .lift => 0xad0
  | .lift (.arithmetic .pow) | .affine .exponentiate => 0x14f0
  | .lift (.arithmetic .mul) | .affine .multiply => 0x15d0
  | .lift (.arithmetic .add) => 0x1940
  | .lift (.arithmetic .sub) => 0x19a0
  | .affine .affine => 0x1430

set_option maxRecDepth 12000 in
private theorem baseOffset (s : State) (r : Routine) :
    (images s.pc r).base = s.pc + BitVec.ofNat 64 (codeOffset r) := by
  cases r with
  | decompress =>
    change s.pc = s.pc + 0#64
    rw [BitVec.add_zero]
  | lift r =>
    cases r with
    | lift => rfl
    | arithmetic r =>
      cases r with
      | mul =>
        change Crypto.P256.ModPow.ARM64.multiplyBase
          (Secp256k1LiftX.ARM64.powAddress (s.pc + 0xad0#64)) = _
        rw [Secp256k1LiftX.ARM64.mul_address]
        change (s.pc + 0xad0#64) + 0xb00#64 = _
        rw [BitVec.add_assoc]
        rfl
      | pow =>
        change (s.pc + 0xad0#64) + 0xa20#64 = _
        rw [BitVec.add_assoc]
        rfl
      | add =>
        change (s.pc + 0xad0#64) + 0xe70#64 = _
        rw [BitVec.add_assoc]
        rfl
      | sub =>
        change (s.pc + 0xad0#64) + 0xed0#64 = _
        rw [BitVec.add_assoc]
        rfl
  | affine r =>
    cases r with
    | affine => rfl
    | exponentiate =>
      change (s.pc + 0x1430#64) + 0xc0#64 = _
      rw [BitVec.add_assoc]
      rfl
    | multiply =>
      change Crypto.P256.ModPow.ARM64.multiplyBase
        (Secp256k1PointAffine.ARM64.powBase (s.pc + 0x1430#64)) = _
      rw [Secp256k1PointAffine.ARM64.multiply_base]
      change (s.pc + 0x1430#64) + 0x1a0#64 = _
      rw [BitVec.add_assoc]
      rfl

set_option maxRecDepth 12000 in
private theorem codeFits (s : State) (r : Routine) :
    codeOffset r + (images s.pc r).code.length ≤ 0x1b88 := by
  cases r with
  | decompress =>
    change codeOffset .decompress + (images 0#64 .decompress).code.length ≤ 0x1b88
    decide +kernel
  | lift r =>
    cases r with
    | lift =>
      change codeOffset (.lift .lift) + (images 0#64 (.lift .lift)).code.length ≤ 0x1b88
      decide +kernel
    | arithmetic r =>
      cases r with
      | mul =>
        change codeOffset (.lift (.arithmetic .mul)) + (images 0#64 (.lift (.arithmetic .mul))).code.length ≤ 0x1b88
        decide +kernel
      | pow =>
        change codeOffset (.lift (.arithmetic .pow)) + (images 0#64 (.lift (.arithmetic .pow))).code.length ≤ 0x1b88
        decide +kernel
      | add =>
        change codeOffset (.lift (.arithmetic .add)) + (images 0#64 (.lift (.arithmetic .add))).code.length ≤ 0x1b88
        decide +kernel
      | sub =>
        change codeOffset (.lift (.arithmetic .sub)) + (images 0#64 (.lift (.arithmetic .sub))).code.length ≤ 0x1b88
        decide +kernel
  | affine r =>
    cases r with
    | affine =>
      change codeOffset (.affine .affine) + (images 0#64 (.affine .affine)).code.length ≤ 0x1b88
      decide +kernel
    | exponentiate =>
      change codeOffset (.affine .exponentiate) + (images 0#64 (.affine .exponentiate)).code.length ≤ 0x1b88
      decide +kernel
    | multiply =>
      change codeOffset (.affine .multiply) + (images 0#64 (.affine .multiply)).code.length ≤ 0x1b88
      decide +kernel

private theorem Entry.imageInside {s : State} (h : Entry s) (r : Routine) (p : Word)
    (hit : (⟨(images s.pc r).base, (images s.pc r).code.length⟩ : Region).Contains p) :
    (linked s).Contains p := by
  rw [baseOffset] at hit
  exact regionSlice_inside _ (codeOffset r) _ h.imageGrant.valid (codeFits s r) p hit

theorem view_projection (s : State) : CPUProjection (view s) = CPUProjection s := by
  cases s
  rfl

theorem view_permissions (s : State) : ScopedPermissions (scope s) (view s).mem :=
  viewMemory_scoped _ _

theorem Entry.view_refines {s : State} (h : Entry s) :
    PermissionRefines (scope s).protected (view s).mem s.mem := by
  apply viewMemory_refines
  intro p held
  rcases held with (source | code) | (scratch | dest)
  · exact readable_materialized h.inputGrant p source
  · exact readable_materialized h.imageGrant p code
  · exact readable_materialized h.stackGrant.toReadable p scratch
  · exact readable_materialized h.outputGrant.toReadable p dest

theorem Entry.admit_view {s : State} (h : Entry s) : Entry (view s) where
  live := h.live
  code r := viewMemory_code (h.code r) (fun p hp => .inl (.inr (h.imageInside r p hp)))
  stackSize := h.stackSize
  stackAligned := h.stackAligned
  codeAlignment := h.codeAlignment
  stackGrant := viewMemory_writable h.stackGrant (fun _ hit => .inl hit)
  inputGrant := viewMemory_readable h.inputGrant (fun _ hit => .inl (.inl hit))
  outputGrant := viewMemory_writable h.outputGrant (fun _ hit => .inr hit)
  imageGrant := viewMemory_readable h.imageGrant (fun _ hit => .inl (.inr hit))
  stackInput := h.stackInput
  stackOutput := h.stackOutput
  stackCode := h.stackCode
  outputInput := h.outputInput
  outputCode := h.outputCode
  modulus := h.modulus
  inverse := h.inverse
  one := h.one
  r2 := h.r2
  seven := h.seven
  exponent := h.exponent

end Discv5.Imported.Secp256k1Decompress.ARM64
