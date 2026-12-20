import Models.Secp256k1SignImage
import Proofs.Secp256k1ECDH.Code
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
open Crypto.Secp256k1.SignImage.RISCV64 (instructions)
open Crypto.Secp256k1.ECDH.RISCV64 (decodeChunk)

abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

/-- Each index is checked against the pinned sign image and decoded by Sail
    with the user-mode extension settings. -/
macro "user_sign16 " idx:num word:term:max : command =>
  `(private theorem $(Lean.mkIdent ((`site).appendAfter (toString idx.getNat))) (m : RegisterMachine)
        (profile : UserDecodeProfile m) : Certificate m $idx := by
      unfold Certificate ChunkImageDecodeAt
      dsimp only
      reseed_sail_decode16 $word in m under profile as callerInstruction
        agrees (decodeChunk instructions[$idx]!))

macro "user_sign32 " idx:num word:term:max : command =>
  `(private theorem $(Lean.mkIdent ((`site).appendAfter (toString idx.getNat))) (m : RegisterMachine)
        (profile : UserDecodeProfile m) : Certificate m $idx := by
      unfold Certificate ChunkImageDecodeAt
      dsimp only
      reseed_sail_decode32 $word in m under profile as callerInstruction
        agrees (decodeChunk instructions[$idx]!))

end Discv5.IDSign.RISCV64.Linux
