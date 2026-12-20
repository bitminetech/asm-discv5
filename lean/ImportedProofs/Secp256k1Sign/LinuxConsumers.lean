import ImportedProofs.Secp256k1Sign.LinuxCurve
import ImportedProofs.Secp256k1Sign.LinuxPublic
import ImportedProofs.Secp256k1Sign.LinuxECDH
import ImportedProofs.Secp256k1Sign.LinuxDecompress
import ImportedProofs.Secp256k1Sign.LinuxVerify

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64 (Addr)
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000

theorem public_key (base : Addr) :
    Checked (Crypto.Secp256k1.PublicKey.RISCV64.imagesAt base) := by
  apply assemble
  intro r
  cases r with
  | main => exact Public.checked
  | multiply child => exact (multiply (Crypto.Secp256k1.PublicKey.RISCV64.mulBase base)).row child
  | affine child => exact (affine (Crypto.Secp256k1.PublicKey.RISCV64.affineBase base)).row child

theorem ecdh (base : Addr) :
    Checked (Crypto.Secp256k1.ECDH.RISCV64.imagesAt base) := by
  apply assemble
  intro r
  cases r with
  | main => exact ECDH.checked
  | lift child => exact (lift_x (Crypto.Secp256k1.ECDH.RISCV64.liftBase base)).row child
  | multiply child => exact (multiply (Crypto.Secp256k1.ECDH.RISCV64.mulBase base)).row child
  | affine child => exact (affine (Crypto.Secp256k1.ECDH.RISCV64.affineBase base)).row child

theorem decompress (base : Addr) :
    Checked (Crypto.Secp256k1.Decompress.RISCV64.imagesAt base) := by
  apply assemble
  intro r
  cases r with
  | main => exact Decompress.checked
  | lift child => exact (lift_x (Crypto.Secp256k1.Decompress.RISCV64.liftBase base)).row child
  | affine child => exact (affine (Crypto.Secp256k1.Decompress.RISCV64.affineBase base)).row child

theorem verify (base : Addr) : Checked (Crypto.Secp256k1.Verify.RISCV64.program base) := by
  apply assemble
  intro r
  cases r
  exact Verify.checked

end Discv5.IDSign.RISCV64.Linux
