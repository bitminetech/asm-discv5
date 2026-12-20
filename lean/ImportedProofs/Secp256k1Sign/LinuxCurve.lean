import ImportedProofs.Secp256k1Sign.LinuxPointMul
import ImportedProofs.Secp256k1Sign.LinuxPointAdd
import ImportedProofs.Secp256k1Sign.LinuxPointDouble
import ImportedProofs.Secp256k1Sign.LinuxFieldAdd
import ImportedProofs.Secp256k1Sign.LinuxFieldSub
import ImportedProofs.Secp256k1Sign.LinuxProduct
import ImportedProofs.Secp256k1Sign.LinuxPower
import ImportedProofs.Secp256k1Sign.LinuxAffine
import ImportedProofs.Secp256k1Sign.LinuxLift

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.Secp256k1
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.Linked (Images)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000

theorem Checked.row {I : Type} {images : Images I} (h : Checked images) (r : I) :
    Body (images.bytes r) (images.decoder r) := ⟨h.packed r, h.valid r, h.decode r⟩

theorem field_body (kind : FieldOp) :
    Body (PointAdd.RISCV64.fieldImage kind) PointMul.RISCV64.decodeChild := by
  cases kind with
  | mul => exact FieldMul.checked
  | add => exact FieldAdd.checked
  | sub => exact FieldSub.checked

theorem multiply (base : Addr) : Checked (PointMul.RISCV64.imagesAt base) := by
  apply assemble
  intro r
  cases r with
  | main => exact PointMul.checked
  | add child =>
    cases child with
    | parent => exact PointAdd.checked
    | field op => exact field_body op
  | double child =>
    cases child with
    | parent => exact PointDouble.checked
    | field op => exact field_body op

theorem affine (base : Addr) : Checked (PointAffine.RISCV64.imagesAt base) := by
  apply assemble
  intro r
  cases r with
  | wrapper => exact Affine.checked
  | leaf child =>
    cases child with
    | power => exact Power.checked
    | multiply => exact Product.checked

theorem lift_x (base : Addr) : Checked (LiftX.RISCV64.imagesAt base) := by
  apply assemble
  intro r
  cases r with
  | wrapper => exact Lift.checked
  | power => exact Power.checked
  | field op =>
    cases op with
    | mul => exact Product.checked
    | add => exact FieldAdd.checked
    | sub => exact FieldSub.checked

end Discv5.IDSign.RISCV64.Linux
