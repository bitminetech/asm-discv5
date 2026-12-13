import ImportedProofs.Secp256k1PointMul.RISCV64.UserReplay
import ImportedProofs.Secp256k1PointMul.RISCV64.UserDecode
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserCertificates
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserCertificates

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.X25519.Invert.RISCV64 (valid)

set_option maxRecDepth 50000 in
private theorem wrapper_packed : instructions.all (fun chunk =>
    @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
private theorem wrapper_valid : instructions.all (fun chunk => (decodeChunk chunk).any valid) = true := by
  decide +kernel

theorem user_certificates (base : Addr) : UserCertificates (familyAt base) where
  packed r chunk hit := by
    cases r with
    | wrapper =>
      have packed := List.all_eq_true.mp wrapper_packed chunk hit
      exact @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance) packed
    | add i => exact (Secp256k1PointAdd.RISCV64.user_certificates (addBase base)).packed i chunk hit
    | double i => exact (Secp256k1PointDouble.RISCV64.user_certificates (doubleBase base)).packed i chunk hit
  valid r chunk op hit decoded := by
    cases r with
    | wrapper =>
      have h := List.all_eq_true.mp wrapper_valid chunk hit
      change decodeChunk chunk = some op at decoded
      simpa only [decoded, Option.any_some] using h
    | add i => exact (Secp256k1PointAdd.RISCV64.user_certificates (addBase base)).valid i chunk op hit decoded
    | double i => exact (Secp256k1PointDouble.RISCV64.user_certificates (doubleBase base)).valid i chunk op hit decoded
  decoder r m profile i hit := by
    cases r with
    | wrapper => exact wrapper_user_decode m profile i hit
    | add r => exact (Secp256k1PointAdd.RISCV64.user_certificates (addBase base)).decoder r m profile i hit
    | double r => exact (Secp256k1PointDouble.RISCV64.user_certificates (doubleBase base)).decoder r m profile i hit

end Discv5.Imported.Secp256k1PointMul.RISCV64
