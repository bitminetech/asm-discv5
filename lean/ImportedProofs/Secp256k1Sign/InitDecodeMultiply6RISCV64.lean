import Proofs.Secp256k1Decompress.RISCVLinked
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Init.RISCV64.Expand

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
open Crypto.Secp256k1.Decompress.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .mul))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .mul))

theorem userMultiply6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 192 ≤ i) (hi : i < 224) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[192]! = #[179, 185, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 50, 1])
  · have native : chunks[193]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[194]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[195]! = #[179, 132, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f784b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 132, 247, 3])
  · have native : chunks[196]! = #[51, 185, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f7b933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 247, 3])
  · have native : chunks[197]! = #[38, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
      agrees (decoder #[38, 147])
  · have native : chunks[198]! = #[179, 52, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009334b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 147, 0])
  · have native : chunks[199]! = #[78, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 147])
  · have native : chunks[200]! = #[179, 57, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013339b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 51, 1])
  · have native : chunks[201]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[202]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[203]! = #[179, 4, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f804b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 248, 3])
  · have native : chunks[204]! = #[51, 57, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f83933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 248, 3])
  · have native : chunks[205]! = #[166, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 147])
  · have native : chunks[206]! = #[179, 180, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0093b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 147, 0])
  · have native : chunks[207]! = #[206, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 147])
  · have native : chunks[208]! = #[179, 185, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0133b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 51, 1])
  · have native : chunks[209]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[210]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[211]! = #[179, 132, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f884b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 132, 248, 3])
  · have native : chunks[212]! = #[51, 185, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f8b933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 248, 3])
  · have native : chunks[213]! = #[38, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 158])
  · have native : chunks[214]! = #[179, 52, 158, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009e34b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 158, 0])
  · have native : chunks[215]! = #[78, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 158])
  · have native : chunks[216]! = #[179, 57, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013e39b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 62, 1])
  · have native : chunks[217]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[218]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[219]! = #[206, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
      agrees (decoder #[206, 158])
  · have native : chunks[220]! = #[51, 191, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013ebf33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 191, 62, 1])
  · have native : chunks[221]! = #[128, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7280#16) in m under profile as callerInstruction
      agrees (decoder #[128, 114])
  · have native : chunks[222]! = #[51, 132, 130, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02828433#32) in m under profile as callerInstruction
      agrees (decoder #[51, 132, 130, 2])
  · have native : chunks[223]! = #[129, 73] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
      agrees (decoder #[129, 73])
  · contradiction

end Discv5.Init.RISCV64.Expand
