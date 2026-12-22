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

theorem userLift5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 160 ≤ i) (hi : i < 192) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[160]! = #[239, 0, 128, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x748000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 128, 116])
  · have native : chunks[161]! = #[136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 0])
  · have native : chunks[162]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[163]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[164]! = #[148, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 16])
  · have native : chunks[165]! = #[239, 0, 208, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 208, 1])
  · have native : chunks[166]! = #[6, 119] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7706#16) in m under profile as callerInstruction
      agrees (decoder #[6, 119])
  · have native : chunks[167]! = #[166, 119] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x77a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 119])
  · have native : chunks[168]! = #[70, 120] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7846#16) in m under profile as callerInstruction
      agrees (decoder #[70, 120])
  · have native : chunks[169]! = #[230, 120] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x78e6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 120])
  · have native : chunks[170]! = #[130, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7282#16) in m under profile as callerInstruction
      agrees (decoder #[130, 114])
  · have native : chunks[171]! = #[51, 71, 87, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00574733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 71, 87, 0])
  · have native : chunks[172]! = #[162, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 114])
  · have native : chunks[173]! = #[179, 199, 87, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0057c7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 199, 87, 0])
  · have native : chunks[174]! = #[194, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72c2#16) in m under profile as callerInstruction
      agrees (decoder #[194, 114])
  · have native : chunks[175]! = #[51, 72, 88, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00584833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 72, 88, 0])
  · have native : chunks[176]! = #[226, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 114])
  · have native : chunks[177]! = #[179, 200, 88, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0058c8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 200, 88, 0])
  · have native : chunks[178]! = #[93, 143] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8f5d#16) in m under profile as callerInstruction
      agrees (decoder #[93, 143])
  · have native : chunks[179]! = #[51, 104, 24, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01186833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 24, 1])
  · have native : chunks[180]! = #[51, 103, 7, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01076733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 7, 1])
  · have native : chunks[181]! = #[21, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4515#16) in m under profile as callerInstruction
      agrees (decoder #[21, 69])
  · have native : chunks[182]! = #[61, 235] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xeb3d#16) in m under profile as callerInstruction
      agrees (decoder #[61, 235])
  · have native : chunks[183]! = #[133, 66] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4285#16) in m under profile as callerInstruction
      agrees (decoder #[133, 66])
  · have native : chunks[184]! = #[22, 225] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe116#16) in m under profile as callerInstruction
      agrees (decoder #[22, 225])
  · have native : chunks[185]! = #[2, 229] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe502#16) in m under profile as callerInstruction
      agrees (decoder #[2, 229])
  · have native : chunks[186]! = #[2, 233] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe902#16) in m under profile as callerInstruction
      agrees (decoder #[2, 233])
  · have native : chunks[187]! = #[2, 237] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xed02#16) in m under profile as callerInstruction
      agrees (decoder #[2, 237])
  · have native : chunks[188]! = #[136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 0])
  · have native : chunks[189]! = #[12, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x010c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 1])
  · have native : chunks[190]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[191]! = #[148, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 16])
  · contradiction

end Discv5.Init.RISCV64.Expand
