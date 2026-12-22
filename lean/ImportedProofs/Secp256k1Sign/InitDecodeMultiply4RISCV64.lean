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

theorem userMultiply4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 128 ≤ i) (hi : i < 160) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[128]! = #[179, 132, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f884b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 132, 248, 3])
  · have native : chunks[129]! = #[51, 185, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f8b933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 248, 3])
  · have native : chunks[130]! = #[38, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 158])
  · have native : chunks[131]! = #[179, 52, 158, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009e34b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 158, 0])
  · have native : chunks[132]! = #[78, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 158])
  · have native : chunks[133]! = #[179, 57, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013e39b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 62, 1])
  · have native : chunks[134]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[135]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[136]! = #[206, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
      agrees (decoder #[206, 158])
  · have native : chunks[137]! = #[51, 191, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013ebf33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 191, 62, 1])
  · have native : chunks[138]! = #[128, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7280#16) in m under profile as callerInstruction
      agrees (decoder #[128, 114])
  · have native : chunks[139]! = #[51, 132, 130, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02828433#32) in m under profile as callerInstruction
      agrees (decoder #[51, 132, 130, 2])
  · have native : chunks[140]! = #[129, 73] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
      agrees (decoder #[129, 73])
  · have native : chunks[141]! = #[132, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6284#16) in m under profile as callerInstruction
      agrees (decoder #[132, 98])
  · have native : chunks[142]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[143]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[144]! = #[166, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 146])
  · have native : chunks[145]! = #[179, 180, 146, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0092b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 146, 0])
  · have native : chunks[146]! = #[206, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 146])
  · have native : chunks[147]! = #[179, 185, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 50, 1])
  · have native : chunks[148]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[149]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[150]! = #[132, 102] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6684#16) in m under profile as callerInstruction
      agrees (decoder #[132, 102])
  · have native : chunks[151]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[152]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[153]! = #[38, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
      agrees (decoder #[38, 147])
  · have native : chunks[154]! = #[179, 52, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009334b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 147, 0])
  · have native : chunks[155]! = #[78, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 147])
  · have native : chunks[156]! = #[179, 57, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013339b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 51, 1])
  · have native : chunks[157]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[158]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[159]! = #[132, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a84#16) in m under profile as callerInstruction
      agrees (decoder #[132, 106])
  · contradiction

end Discv5.Init.RISCV64.Expand
