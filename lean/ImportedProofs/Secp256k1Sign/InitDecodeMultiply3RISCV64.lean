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

theorem userMultiply3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 128) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[96]! = #[38, 159] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9f26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 159])
  · have native : chunks[97]! = #[154, 130] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x829a#16) in m under profile as callerInstruction
      agrees (decoder #[154, 130])
  · have native : chunks[98]! = #[30, 131] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x831e#16) in m under profile as callerInstruction
      agrees (decoder #[30, 131])
  · have native : chunks[99]! = #[242, 131] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x83f2#16) in m under profile as callerInstruction
      agrees (decoder #[242, 131])
  · have native : chunks[100]! = #[118, 142] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8e76#16) in m under profile as callerInstruction
      agrees (decoder #[118, 142])
  · have native : chunks[101]! = #[250, 142] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8efa#16) in m under profile as callerInstruction
      agrees (decoder #[250, 142])
  · have native : chunks[102]! = #[131, 63, 134, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00863f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 63, 134, 0])
  · have native : chunks[103]! = #[129, 73] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
      agrees (decoder #[129, 73])
  · have native : chunks[104]! = #[179, 4, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f704b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 247, 3])
  · have native : chunks[105]! = #[51, 57, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f73933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 247, 3])
  · have native : chunks[106]! = #[166, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 146])
  · have native : chunks[107]! = #[179, 180, 146, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0092b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 146, 0])
  · have native : chunks[108]! = #[206, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 146])
  · have native : chunks[109]! = #[179, 185, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 50, 1])
  · have native : chunks[110]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[111]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[112]! = #[179, 132, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f784b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 132, 247, 3])
  · have native : chunks[113]! = #[51, 185, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f7b933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 247, 3])
  · have native : chunks[114]! = #[38, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
      agrees (decoder #[38, 147])
  · have native : chunks[115]! = #[179, 52, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009334b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 147, 0])
  · have native : chunks[116]! = #[78, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 147])
  · have native : chunks[117]! = #[179, 57, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013339b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 51, 1])
  · have native : chunks[118]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[119]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[120]! = #[179, 4, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f804b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 248, 3])
  · have native : chunks[121]! = #[51, 57, 248, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f83933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 248, 3])
  · have native : chunks[122]! = #[166, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 147])
  · have native : chunks[123]! = #[179, 180, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0093b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 147, 0])
  · have native : chunks[124]! = #[206, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 147])
  · have native : chunks[125]! = #[179, 185, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0133b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 51, 1])
  · have native : chunks[126]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[127]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · contradiction

end Discv5.Init.RISCV64.Expand
