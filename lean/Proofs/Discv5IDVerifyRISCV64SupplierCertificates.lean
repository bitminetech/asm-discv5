import Proofs.Discv5IDVerifyRISCV64SupplierFamily
import ImportedProofs.Secp256k1Sign.LinuxConsumers

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.Secp256k1 Crypto.Secp256k1.Verify Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

open Discv5.IDSign.RISCV64.Linux (Checked assemble verify lift_x multiply affine)

theorem user_certificates (base : Addr) : Checked (images base) := by
  apply assemble
  intro r
  cases r with
  | main => exact (verify base).row ()
  | lift child => exact (lift_x (liftBase base)).row child
  | multiply child => exact (multiply (base + destination .multiply)).row child
  | affine child => exact (affine (base + destination .affine)).row child

end Discv5.IDVerify.Supplier.RISCV64
