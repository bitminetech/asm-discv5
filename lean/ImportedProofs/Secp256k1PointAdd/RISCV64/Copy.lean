import ImportedProofs.Secp256k1PointDouble.RISCV64.Copy
import ImportedProofs.Secp256k1PointAdd.RISCV64.Geometry
import Proofs.P256ModPow.RISCVCopyAccess
import Proofs.X25519Invert.RISCV64Copy

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (copyPrefix)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

theorem capture_shape : entry.drop 19 = copyPrefix 11 2 0 0 4 2 12 ++ copyPrefix 12 2 0 96 4 2 12 := by decide +kernel

theorem publish_shape : leave.take 24 = copyPrefix 2 9 352 0 2 4 12 := by decide +kernel

export Secp256k1PointDouble.RISCV64 (copied_value)

end Discv5.Imported.Secp256k1PointAdd.RISCV64
