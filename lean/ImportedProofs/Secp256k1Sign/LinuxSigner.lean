import ImportedProofs.Secp256k1Sign.LinuxImage
import ImportedProofs.Secp256k1Sign.LinuxShape

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.Secp256k1.Sign.RISCV64 (program)
open Crypto.RISCV64 (Addr)
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem signer (base : Addr) : Checked (program base) where
  packed _ := packed
  valid _ := List.all_eq_true.mp valid_image
  decode _ := decoded

end Discv5.IDSign.RISCV64.Linux
