import Proofs.Secp256k1PublicKey.RISCVLinked
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Init.RISCV64.KeyCall

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
open Crypto.Secp256k1.PublicKey.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (imagesAt 0).bytes (.multiply .main)
private abbrev decoder := (imagesAt 0).decoder (.multiply .main)

theorem keyMul3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 125) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[96]! = #[162, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 114])
  · have native : chunks[97]! = #[35, 180, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 2])
  · have native : chunks[98]! = #[194, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72c2#16) in m under profile as callerInstruction
      agrees (decoder #[194, 114])
  · have native : chunks[99]! = #[35, 184, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 2])
  · have native : chunks[100]! = #[226, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 114])
  · have native : chunks[101]! = #[35, 188, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 2])
  · have native : chunks[102]! = #[134, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6286#16) in m under profile as callerInstruction
      agrees (decoder #[134, 98])
  · have native : chunks[103]! = #[35, 176, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 4])
  · have native : chunks[104]! = #[166, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 98])
  · have native : chunks[105]! = #[35, 180, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 4])
  · have native : chunks[106]! = #[198, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62c6#16) in m under profile as callerInstruction
      agrees (decoder #[198, 98])
  · have native : chunks[107]! = #[35, 184, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 4])
  · have native : chunks[108]! = #[230, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62e6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 98])
  · have native : chunks[109]! = #[35, 188, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 4])
  · have native : chunks[110]! = #[146, 112] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7092#16) in m under profile as callerInstruction
      agrees (decoder #[146, 112])
  · have native : chunks[111]! = #[50, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7432#16) in m under profile as callerInstruction
      agrees (decoder #[50, 116])
  · have native : chunks[112]! = #[210, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x74d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 116])
  · have native : chunks[113]! = #[114, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7972#16) in m under profile as callerInstruction
      agrees (decoder #[114, 121])
  · have native : chunks[114]! = #[150, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6996#16) in m under profile as callerInstruction
      agrees (decoder #[150, 105])
  · have native : chunks[115]! = #[54, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a36#16) in m under profile as callerInstruction
      agrees (decoder #[54, 106])
  · have native : chunks[116]! = #[214, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6ad6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 106])
  · have native : chunks[117]! = #[118, 107] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6b76#16) in m under profile as callerInstruction
      agrees (decoder #[118, 107])
  · have native : chunks[118]! = #[150, 123] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7b96#16) in m under profile as callerInstruction
      agrees (decoder #[150, 123])
  · have native : chunks[119]! = #[54, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7c36#16) in m under profile as callerInstruction
      agrees (decoder #[54, 124])
  · have native : chunks[120]! = #[214, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7cd6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 124])
  · have native : chunks[121]! = #[118, 125] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7d76#16) in m under profile as callerInstruction
      agrees (decoder #[118, 125])
  · have native : chunks[122]! = #[154, 109] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6d9a#16) in m under profile as callerInstruction
      agrees (decoder #[154, 109])
  · have native : chunks[123]! = #[89, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6159#16) in m under profile as callerInstruction
      agrees (decoder #[89, 97])
  · have native : chunks[124]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
