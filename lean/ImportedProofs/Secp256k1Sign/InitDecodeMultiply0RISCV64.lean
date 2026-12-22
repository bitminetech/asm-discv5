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

theorem userMultiply0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[1, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1101#16) in m under profile as callerInstruction
      agrees (decoder #[1, 17])
  · have native : chunks[1]! = #[34, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe022#16) in m under profile as callerInstruction
      agrees (decoder #[34, 224])
  · have native : chunks[2]! = #[38, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe426#16) in m under profile as callerInstruction
      agrees (decoder #[38, 228])
  · have native : chunks[3]! = #[74, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe84a#16) in m under profile as callerInstruction
      agrees (decoder #[74, 232])
  · have native : chunks[4]! = #[78, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec4e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 236])
  · have native : chunks[5]! = #[170, 130] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x82aa#16) in m under profile as callerInstruction
      agrees (decoder #[170, 130])
  · have native : chunks[6]! = #[54, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8536#16) in m under profile as callerInstruction
      agrees (decoder #[54, 133])
  · have native : chunks[7]! = #[178, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x86b2#16) in m under profile as callerInstruction
      agrees (decoder #[178, 134])
  · have native : chunks[8]! = #[46, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x862e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 134])
  · have native : chunks[9]! = #[150, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8596#16) in m under profile as callerInstruction
      agrees (decoder #[150, 133])
  · have native : chunks[10]! = #[152, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6198#16) in m under profile as callerInstruction
      agrees (decoder #[152, 97])
  · have native : chunks[11]! = #[156, 101] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x659c#16) in m under profile as callerInstruction
      agrees (decoder #[156, 101])
  · have native : chunks[12]! = #[3, 184, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0105b803#32) in m under profile as callerInstruction
      agrees (decoder #[3, 184, 5, 1])
  · have native : chunks[13]! = #[131, 184, 133, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0185b883#32) in m under profile as callerInstruction
      agrees (decoder #[131, 184, 133, 1])
  · have native : chunks[14]! = #[129, 66] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4281#16) in m under profile as callerInstruction
      agrees (decoder #[129, 66])
  · have native : chunks[15]! = #[1, 67] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4301#16) in m under profile as callerInstruction
      agrees (decoder #[1, 67])
  · have native : chunks[16]! = #[129, 67] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4381#16) in m under profile as callerInstruction
      agrees (decoder #[129, 67])
  · have native : chunks[17]! = #[1, 78] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4e01#16) in m under profile as callerInstruction
      agrees (decoder #[1, 78])
  · have native : chunks[18]! = #[129, 78] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4e81#16) in m under profile as callerInstruction
      agrees (decoder #[129, 78])
  · have native : chunks[19]! = #[131, 63, 6, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00063f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 63, 6, 0])
  · have native : chunks[20]! = #[129, 73] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
      agrees (decoder #[129, 73])
  · have native : chunks[21]! = #[179, 4, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f704b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 247, 3])
  · have native : chunks[22]! = #[51, 57, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f73933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 247, 3])
  · have native : chunks[23]! = #[166, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 146])
  · have native : chunks[24]! = #[179, 180, 146, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0092b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 146, 0])
  · have native : chunks[25]! = #[206, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 146])
  · have native : chunks[26]! = #[179, 185, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 50, 1])
  · have native : chunks[27]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[28]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[29]! = #[179, 132, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f784b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 132, 247, 3])
  · have native : chunks[30]! = #[51, 185, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f7b933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 247, 3])
  · have native : chunks[31]! = #[38, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
      agrees (decoder #[38, 147])
  · contradiction

end Discv5.Init.RISCV64.Expand
