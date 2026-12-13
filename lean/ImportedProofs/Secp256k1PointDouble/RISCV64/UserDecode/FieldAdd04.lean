import Models.ModularAddImage
import Models.RISCV64SailDecodeAES
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.P256.ModAdd.RISCV64 (instructions)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt aesInstruction decodeChunk instructions

private theorem FieldAdd04At64 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 64 := by
  have native : instructions[64]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as aesInstruction
    agrees (decodeChunk #[130, 128])

def FieldAdd04Indexes : List Nat := [64]

theorem FieldAdd04Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldAdd04Indexes) : Certificate m i := by
  simp only [FieldAdd04Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | ⟨⟩
  · exact FieldAdd04At64 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
