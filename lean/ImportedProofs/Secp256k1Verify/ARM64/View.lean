import ImportedProofs.Secp256k1Verify.ARM64.PointGeometry

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State Program)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_code viewMemory_readable viewMemory_writable
  viewMemory_scoped viewMemory_refines readable_materialized)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def scope (s : State) : BorrowScope where
  shared p := (input s).Contains p ∨ (hash s).Contains p ∨
    (signature s).Contains p ∨ (linked s).Contains p
  exclusive p := (stack s).Contains p ∨ (output s).Contains p

noncomputable def view (s : State) : State := scopedState (scope s) s

def codeOffset : Routine → Nat
  | .verify => 0
  | .lift .lift => 0x320
  | .lift (.arithmetic .pow) | .affine .exponentiate => 0xd40
  | .lift (.arithmetic .mul) | .affine .multiply => 0xe20
  | .lift (.arithmetic .add) => 0x1190
  | .lift (.arithmetic .sub) => 0x11f0
  | .affine .affine => 0xc80
  | .pointMul i => Mul.codeOffset i
  | .pointAdd i => Mul.codeOffset (.add i)

private theorem baseOffset (s : State) (r : Routine) :
    (images s.pc r).base = s.pc + BitVec.ofNat 64 (codeOffset r) := by
  cases r with
  | verify =>
    change s.pc = s.pc + 0#64
    rw [BitVec.add_zero]
  | lift r =>
    cases r with
    | lift => rfl
    | arithmetic r =>
      cases r with
      | mul =>
        change Crypto.P256.ModPow.ARM64.multiplyBase
          (Secp256k1LiftX.ARM64.powAddress (s.pc + 0x320#64)) = _
        rw [Secp256k1LiftX.ARM64.mul_address]
        change (s.pc + 0x320#64) + 0xb00#64 = _
        rw [BitVec.add_assoc]
        rfl
      | pow =>
        change (s.pc + 0x320#64) + 0xa20#64 = _
        rw [BitVec.add_assoc]
        rfl
      | add =>
        change (s.pc + 0x320#64) + 0xe70#64 = _
        rw [BitVec.add_assoc]
        rfl
      | sub =>
        change (s.pc + 0x320#64) + 0xed0#64 = _
        rw [BitVec.add_assoc]
        rfl
  | affine r =>
    cases r with
    | affine => rfl
    | exponentiate =>
      change (s.pc + 0xc80#64) + 0xc0#64 = _
      rw [BitVec.add_assoc]
      rfl
    | multiply =>
      change Crypto.P256.ModPow.ARM64.multiplyBase
        (Secp256k1PointAffine.ARM64.powBase (s.pc + 0xc80#64)) = _
      rw [Secp256k1PointAffine.ARM64.multiply_base]
      change (s.pc + 0xc80#64) + 0x1a0#64 = _
      rw [BitVec.add_assoc]
      rfl
  | pointMul i =>
    change (Secp256k1PointMul.ARM64.images _ i).base = _
    rw [Secp256k1PointMul.ARM64.image_base, Mul.extent]
    rfl
  | pointAdd i =>
    have baseEq : s.pc + 0x670#64 = Secp256k1PointMul.ARM64.addBase (s.pc + 0x500#64) := by
      change _ = (s.pc + 0x500#64) + 0x170#64
      rw [BitVec.add_assoc]
      rfl
    change (Secp256k1PointAdd.ARM64.images (s.pc + 0x670#64) i).base = _
    rw [baseEq]
    change (Secp256k1PointMul.ARM64.images (s.pc + BitVec.ofNat 64 pointMulOffset) (.add i)).base = _
    rw [Secp256k1PointMul.ARM64.image_base, Mul.extent]
    rfl

private theorem codeFits (s : State) (r : Routine) :
    codeOffset r + (images s.pc r).code.length ≤ 0x1418 := by
  cases r with
  | verify =>
    change codeOffset .verify + (images 0#64 .verify).code.length ≤ 0x1418
    decide +kernel
  | lift r =>
    cases r with
    | lift =>
      change codeOffset (.lift .lift) + (images 0#64 (.lift .lift)).code.length ≤ 0x1418
      decide +kernel
    | arithmetic r =>
      cases r with
      | mul =>
        change codeOffset (.lift (.arithmetic .mul)) + (images 0#64 (.lift (.arithmetic .mul))).code.length ≤ 0x1418
        decide +kernel
      | pow =>
        change codeOffset (.lift (.arithmetic .pow)) + (images 0#64 (.lift (.arithmetic .pow))).code.length ≤ 0x1418
        decide +kernel
      | add =>
        change codeOffset (.lift (.arithmetic .add)) + (images 0#64 (.lift (.arithmetic .add))).code.length ≤ 0x1418
        decide +kernel
      | sub =>
        change codeOffset (.lift (.arithmetic .sub)) + (images 0#64 (.lift (.arithmetic .sub))).code.length ≤ 0x1418
        decide +kernel
  | affine r =>
    cases r with
    | affine =>
      change codeOffset (.affine .affine) + (images 0#64 (.affine .affine)).code.length ≤ 0x1418
      decide +kernel
    | exponentiate =>
      change codeOffset (.affine .exponentiate) + (images 0#64 (.affine .exponentiate)).code.length ≤ 0x1418
      decide +kernel
    | multiply =>
      change codeOffset (.affine .multiply) + (images 0#64 (.affine .multiply)).code.length ≤ 0x1418
      decide +kernel
  | pointMul i =>
    change Mul.codeOffset i + (Secp256k1PointMul.ARM64.images _ i).code.length ≤ _
    rw [Secp256k1PointMul.ARM64.image_bytes, Mul.extent]
    exact Mul.codeEnds i
  | pointAdd i =>
    have baseEq : s.pc + 0x670#64 = Secp256k1PointMul.ARM64.addBase (s.pc + 0x500#64) := by
      change _ = (s.pc + 0x500#64) + 0x170#64
      rw [BitVec.add_assoc]
      rfl
    change Mul.codeOffset (.add i) + (Secp256k1PointAdd.ARM64.images (s.pc + 0x670#64) i).code.length ≤ _
    rw [baseEq]
    change Mul.codeOffset (.add i) +
      (Secp256k1PointMul.ARM64.images (s.pc + BitVec.ofNat 64 pointMulOffset) (.add i)).code.length ≤ _
    rw [Secp256k1PointMul.ARM64.image_bytes, Mul.extent]
    exact Mul.codeEnds (.add i)

theorem Entry.imageInside {s : State} (h : Entry s) (r : Routine) (p : Word)
    (hit : (⟨(images s.pc r).base, (images s.pc r).code.length⟩ : Region).Contains p) :
    (linked s).Contains p := by
  rw [baseOffset] at hit
  exact regionSlice_inside _ (codeOffset r) _ h.imageGrant.valid (codeFits s r) p hit

theorem Entry.regionValid {s : State} (h : Entry s) (r : Routine) :
    (⟨(images s.pc r).base, (images s.pc r).code.length⟩ : Region).Valid := by
  rw [baseOffset]
  exact regionSlice_valid _ (codeOffset r) _ h.imageGrant.valid (codeFits s r)

theorem view_permissions (s : State) : ScopedPermissions (scope s) (view s).mem :=
  viewMemory_scoped _ _

theorem Entry.view_refines {s : State} (h : Entry s) :
    PermissionRefines (scope s).protected (view s).mem s.mem := by
  apply viewMemory_refines
  intro p held
  rcases held with (source | message | signature | code) | (scratch | dest)
  · exact readable_materialized h.inputGrant p source
  · exact readable_materialized h.hashGrant p message
  · exact readable_materialized h.signatureGrant p signature
  · exact readable_materialized h.imageGrant p code
  · exact readable_materialized h.stackGrant.toReadable p scratch
  · exact readable_materialized h.outputGrant.toReadable p dest

theorem Entry.admitView {s : State} (h : Entry s) : Entry (view s) where
  live := h.live
  code r := viewMemory_code (h.code r) (fun p hp => .inl (.inr (.inr (.inr (h.imageInside r p hp)))))
  stackSize := h.stackSize
  stackAligned := h.stackAligned
  codeAlignment := h.codeAlignment
  stackGrant := viewMemory_writable h.stackGrant (fun _ hit => .inl hit)
  inputGrant := viewMemory_readable h.inputGrant (fun _ hit => .inl (.inl hit))
  hashGrant := viewMemory_readable h.hashGrant (fun _ hit => .inl (.inr (.inl hit)))
  signatureGrant := viewMemory_readable h.signatureGrant (fun _ hit => .inl (.inr (.inr (.inl hit))))
  outputGrant := viewMemory_writable h.outputGrant (fun _ hit => .inr hit)
  imageGrant := viewMemory_readable h.imageGrant (fun _ hit => .inl (.inr (.inr (.inr hit))))
  continuationAligned := h.continuationAligned
  continuationOutside := h.continuationOutside
  stackInput := h.stackInput
  stackHash := h.stackHash
  stackSignature := h.stackSignature
  stackOutput := h.stackOutput
  stackCode := h.stackCode
  outputInput := h.outputInput
  outputHash := h.outputHash
  outputSignature := h.outputSignature
  outputCode := h.outputCode
  modulus := h.modulus
  inverse := h.inverse
  one := h.one
  r2 := h.r2
  seven := h.seven
  exponent := h.exponent
  orderValue := h.orderValue
  orderInverse := h.orderInverse
  orderOne := h.orderOne
  orderR2 := h.orderR2
  inverseExponent := h.inverseExponent
  lowS := h.lowS

theorem CurveConstants.view {s : State} (h : CurveConstants s) : CurveConstants (view s) :=
  ⟨h.gx, h.gy, h.b3, h.exp⟩

theorem fetch_inside {p : Program} {addr : Word} {op : Arm64.Instr}
    (valid : (⟨p.base, p.code.length⟩ : Region).Valid) (fetched : p.fetch addr = some op) :
    (⟨p.base, p.code.length⟩ : Region).Contains addr := by
  let off := (addr - p.base).toNat
  have inside : off < p.code.length := by
    by_contra outside
    have dropped : p.code.drop off = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    unfold Arm64.Program.fetch Arm64.Program.readWordOff at fetched
    change (if (p.externAt? addr).isSome then none else
      (if off % 4 ≠ 0 then none else match p.code.drop off with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode) = some op at fetched
    rw [dropped] at fetched
    split at fetched
    · contradiction
    · split at fetched <;> contradiction
  have add : p.base + BitVec.ofNat 64 off = addr := by
    change p.base + BitVec.ofNat 64 (addr - p.base).toNat = addr
    rw [BitVec.ofNat_toNat]
    bv_omega
  rw [← add]
  exact caller_region_contains_offset _ valid _ inside

theorem Entry.continuationUnfetched {s : State} (h : Entry s) (r : Routine) :
    (images s.pc r).fetch (s.readReg64 .lr) = none := by
  cases matchCase : (images s.pc r).fetch (s.readReg64 .lr) with
  | none => rfl
  | some i => exact (h.continuationOutside (h.imageInside r _ (fetch_inside (h.regionValid r) matchCase))).elim

end Discv5.Imported.Secp256k1Verify.ARM64
