import ImportedProofs.Secp256k1PointAdd.RISCV64.UserStep
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode
import ImportedProofs.Secp256k1PointDouble.RISCV64.FieldUserDecode
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserCertificates

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open LeanRV64D
open Secp256k1PointDouble.RISCV64 (field_add_user_decode field_sub_user_decode)
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction valid)

private theorem lift_aes_projection {width : Nat} {ast : instruction} {op}
    (decoded : aesInstruction (width, ast) = some op) :
    callerInstruction (width, ast) = some (.core op) := by
  unfold callerInstruction
  split
  next count src dst shape =>
    change ast = .RTYPE (count, src, dst, .SRL) at shape
    subst ast
    simp [aesInstruction, polyInstruction, chachaInstruction, hmacInstruction, shaInstruction,
      scalarOp, expanded, Crypto.RISCV64.SailPort.scalar] at decoded
  · simp [decoded]

private theorem lift_aes_decode {bytes : List (Array UInt8)} {m : RegisterMachine} {i : Nat}
    (decoded : ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk bytes m i) :
    ChunkImageDecodeAt callerInstruction (fun b => (Crypto.AES128CTR.RISCV64.decodeChunk b).map .core)
      bytes m i := by
  obtain ⟨width, ast, legacy, sail, projected, native⟩ := decoded
  exact ⟨width, ast, .core legacy, sail, lift_aes_projection projected, congrArg (Option.map Crypto.X25519.Invert.RISCV64.Op.core) native⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private theorem packed_images (r : Image) :
    ((familyAt 0).bytes r).all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  cases r with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private theorem valid_images (r : Image) :
    ((familyAt 0).bytes r).all (fun chunk => (((familyAt 0).decoder r chunk).any valid)) = true := by
  cases r with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

theorem user_certificates (base : Addr) : UserCertificates (familyAt base) where
  packed r chunk member := by
    have h : chunk ∈ (familyAt 0).bytes r := member
    exact @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)
      (List.all_eq_true.mp (packed_images r) chunk h)
  valid r chunk op member decoded := by
    have h : chunk ∈ (familyAt 0).bytes r := member
    have d : (familyAt 0).decoder r chunk = some op := decoded
    simpa only [d, Option.any_some] using List.all_eq_true.mp (valid_images r) chunk h
  decoder r m profile i := by
    cases r with
    | wrapper => exact wrapper_user_decode m profile i
    | child op =>
      cases op with
      | add => exact fun bound => lift_aes_decode (field_add_user_decode m profile i bound)
      | sub => exact fun bound => lift_aes_decode (field_sub_user_decode m profile i bound)
      | mul => exact (Secp256k1PointAffine.RISCV64.affine_user_certificates 0).decoder .multiply m profile i

end Discv5.Imported.Secp256k1PointAdd.RISCV64
