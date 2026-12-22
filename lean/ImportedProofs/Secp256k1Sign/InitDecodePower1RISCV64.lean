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

private abbrev chunks := (imagesAt 0).bytes (.lift .power)
private abbrev decoder := (imagesAt 0).decoder (.lift .power)

theorem userPower1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 64) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[22, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 252])
  · have native : chunks[33]! = #[19, 10, 240, 15] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0ff00a13#32) in m under profile as callerInstruction
      agrees (decoder #[19, 10, 240, 15])
  · have native : chunks[34]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[35]! = #[12, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 16])
  · have native : chunks[36]! = #[78, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x864e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 134])
  · have native : chunks[37]! = #[148, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 0])
  · have native : chunks[38]! = #[239, 0, 32, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x082000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 8])
  · have native : chunks[39]! = #[134, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6286#16) in m under profile as callerInstruction
      agrees (decoder #[134, 98])
  · have native : chunks[40]! = #[22, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 240])
  · have native : chunks[41]! = #[166, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 98])
  · have native : chunks[42]! = #[22, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 244])
  · have native : chunks[43]! = #[198, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62c6#16) in m under profile as callerInstruction
      agrees (decoder #[198, 98])
  · have native : chunks[44]! = #[22, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 248])
  · have native : chunks[45]! = #[230, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62e6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 98])
  · have native : chunks[46]! = #[22, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 252])
  · have native : chunks[47]! = #[147, 82, 106, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x006a5293#32) in m under profile as callerInstruction
      agrees (decoder #[147, 82, 106, 0])
  · have native : chunks[48]! = #[142, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x028e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 2])
  · have native : chunks[49]! = #[202, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 146])
  · have native : chunks[50]! = #[131, 178, 2, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0002b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 2, 0])
  · have native : chunks[51]! = #[179, 210, 66, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0142d2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 210, 66, 1])
  · have native : chunks[52]! = #[147, 242, 18, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0012f293#32) in m under profile as callerInstruction
      agrees (decoder #[147, 242, 18, 0])
  · have native : chunks[53]! = #[99, 136, 2, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00028863#32) in m under profile as callerInstruction
      agrees (decoder #[99, 136, 2, 0])
  · have native : chunks[54]! = #[136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 0])
  · have native : chunks[55]! = #[138, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 133])
  · have native : chunks[56]! = #[78, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x864e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 134])
  · have native : chunks[57]! = #[20, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1014#16) in m under profile as callerInstruction
      agrees (decoder #[20, 16])
  · have native : chunks[58]! = #[239, 0, 224, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04e000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 4])
  · have native : chunks[59]! = #[125, 26] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1a7d#16) in m under profile as callerInstruction
      agrees (decoder #[125, 26])
  · have native : chunks[60]! = #[227, 95, 10, 250] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xfa0a5fe3#32) in m under profile as callerInstruction
      agrees (decoder #[227, 95, 10, 250])
  · have native : chunks[61]! = #[130, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7282#16) in m under profile as callerInstruction
      agrees (decoder #[130, 114])
  · have native : chunks[62]! = #[35, 176, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 0])
  · have native : chunks[63]! = #[162, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 114])
  · contradiction

end Discv5.Init.RISCV64.Expand
