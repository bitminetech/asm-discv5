import ImportedProofs.Secp256k1ECDH.RISCV64.Validation
import ImportedProofs.Secp256k1PublicKey.RISCV64.Front

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Secp256k1PublicKey.RISCV64 (readScalar decodeChunk ScalarRead)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem scalar_code :
    ((instructions.drop 20).take 88).mapM decodeChunk =
      some ((readScalar 0).map fun op => .core (.core op)) ∧
    byteLength (instructions.take 20) = 44 := by decide +kernel

theorem read_scalar (s : CPU) : ScalarRead 0 s (runDecoded (readScalar 0) s) :=
  Secp256k1PublicKey.RISCV64.read_scalar 0 s

end Discv5.Imported.Secp256k1ECDH.RISCV64
