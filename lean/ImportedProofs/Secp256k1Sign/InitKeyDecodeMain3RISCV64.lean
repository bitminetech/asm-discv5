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

private abbrev chunks := (imagesAt 0).bytes .main
private abbrev decoder := (imagesAt 0).decoder .main

theorem keyMain3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 128) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[96]! = #[131, 207, 212, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 212, 1])
  · have native : chunks[97]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[98]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[99]! = #[131, 207, 228, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01e4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 228, 1])
  · have native : chunks[100]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[101]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[102]! = #[131, 207, 244, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 244, 1])
  · have native : chunks[103]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[104]! = #[51, 101, 247, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00f76533#32) in m under profile as callerInstruction
      agrees (decoder #[51, 101, 247, 0])
  · have native : chunks[105]! = #[51, 101, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01056533#32) in m under profile as callerInstruction
      agrees (decoder #[51, 101, 5, 1])
  · have native : chunks[106]! = #[51, 101, 21, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01156533#32) in m under profile as callerInstruction
      agrees (decoder #[51, 101, 21, 1])
  · have native : chunks[107]! = #[51, 53, 160, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00a03533#32) in m under profile as callerInstruction
      agrees (decoder #[51, 53, 160, 0])
  · have native : chunks[108]! = #[23, 63, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00003f17#32) in m under profile as callerInstruction
      agrees (decoder #[23, 63, 0, 0])
  · have native : chunks[109]! = #[19, 15, 143, 195] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xc38f0f13#32) in m under profile as callerInstruction
      agrees (decoder #[19, 15, 143, 195])
  · have native : chunks[110]! = #[3, 51, 15, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x000f3303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 51, 15, 0])
  · have native : chunks[111]! = #[179, 53, 103, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x006735b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 53, 103, 0])
  · have native : chunks[112]! = #[3, 51, 143, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x008f3303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 51, 143, 0])
  · have native : chunks[113]! = #[179, 179, 103, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0067b3b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 179, 103, 0])
  · have native : chunks[114]! = #[51, 142, 103, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40678e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 142, 103, 64])
  · have native : chunks[115]! = #[51, 62, 190, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00be3e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 62, 190, 0])
  · have native : chunks[116]! = #[179, 229, 195, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c3e5b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 229, 195, 1])
  · have native : chunks[117]! = #[3, 51, 15, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x010f3303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 51, 15, 1])
  · have native : chunks[118]! = #[179, 51, 104, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x006833b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 51, 104, 0])
  · have native : chunks[119]! = #[51, 14, 104, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40680e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 14, 104, 64])
  · have native : chunks[120]! = #[51, 62, 190, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00be3e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 62, 190, 0])
  · have native : chunks[121]! = #[179, 229, 195, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c3e5b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 229, 195, 1])
  · have native : chunks[122]! = #[3, 51, 143, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x018f3303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 51, 143, 1])
  · have native : chunks[123]! = #[179, 179, 104, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0068b3b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 179, 104, 0])
  · have native : chunks[124]! = #[51, 142, 104, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40688e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 142, 104, 64])
  · have native : chunks[125]! = #[51, 62, 190, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00be3e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 62, 190, 0])
  · have native : chunks[126]! = #[179, 229, 195, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c3e5b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 229, 195, 1])
  · have native : chunks[127]! = #[233, 141] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8de9#16) in m under profile as callerInstruction
      agrees (decoder #[233, 141])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
