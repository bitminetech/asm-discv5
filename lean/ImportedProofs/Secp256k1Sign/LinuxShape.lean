import ImportedProofs.Secp256k1Sign.LinuxRun
import Proofs.Secp256k1Sign.RISCVReplay

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort
open Crypto.Secp256k1.Sign.RISCV64 (program)
open Crypto.Secp256k1.SignImage.RISCV64 (instructions)
open Crypto.Secp256k1.ECDH.RISCV64 (decodeChunk)

set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

private theorem packed_image :
    instructions.all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  decide +kernel

theorem packed (chunk : Array UInt8) (member : chunk ∈ instructions) : ChunkPacked chunk :=
  @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)
    (List.all_eq_true.mp packed_image _ member)

theorem valid_image :
    instructions.all (fun chunk => (decodeChunk chunk).any allowedOp) = true := by
  decide +kernel

end Discv5.IDSign.RISCV64.Linux
