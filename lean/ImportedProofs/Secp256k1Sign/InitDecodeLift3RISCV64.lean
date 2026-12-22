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

private abbrev chunks := (imagesAt 0).bytes (.lift .wrapper)
private abbrev decoder := (imagesAt 0).decoder (.lift .wrapper)

theorem userLift3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 128) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[96]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[97]! = #[131, 79, 201, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 201, 1])
  · have native : chunks[98]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[99]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[100]! = #[131, 79, 217, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 217, 1])
  · have native : chunks[101]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[102]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[103]! = #[131, 79, 233, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01e94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 233, 1])
  · have native : chunks[104]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[105]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[106]! = #[131, 79, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 249, 1])
  · have native : chunks[107]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[108]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[109]! = #[131, 79, 9, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02094f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 9, 2])
  · have native : chunks[110]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[111]! = #[3, 179, 13, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x000db303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 179, 13, 0])
  · have native : chunks[112]! = #[179, 50, 103, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x006732b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 50, 103, 0])
  · have native : chunks[113]! = #[3, 179, 141, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x008db303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 179, 141, 0])
  · have native : chunks[114]! = #[179, 179, 103, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0067b3b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 179, 103, 0])
  · have native : chunks[115]! = #[51, 142, 103, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40678e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 142, 103, 64])
  · have native : chunks[116]! = #[51, 62, 94, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x005e3e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 62, 94, 0])
  · have native : chunks[117]! = #[179, 226, 195, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c3e2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 226, 195, 1])
  · have native : chunks[118]! = #[3, 179, 13, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x010db303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 179, 13, 1])
  · have native : chunks[119]! = #[179, 51, 104, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x006833b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 51, 104, 0])
  · have native : chunks[120]! = #[51, 14, 104, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40680e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 14, 104, 64])
  · have native : chunks[121]! = #[51, 62, 94, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x005e3e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 62, 94, 0])
  · have native : chunks[122]! = #[179, 226, 195, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c3e2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 226, 195, 1])
  · have native : chunks[123]! = #[3, 179, 141, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x018db303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 179, 141, 1])
  · have native : chunks[124]! = #[179, 179, 104, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0068b3b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 179, 104, 0])
  · have native : chunks[125]! = #[51, 142, 104, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40688e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 142, 104, 64])
  · have native : chunks[126]! = #[51, 62, 94, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x005e3e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 62, 94, 0])
  · have native : chunks[127]! = #[179, 226, 195, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c3e2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 226, 195, 1])
  · contradiction

end Discv5.Init.RISCV64.Expand
