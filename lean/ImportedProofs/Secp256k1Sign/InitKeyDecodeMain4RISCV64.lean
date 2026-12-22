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

theorem keyMain4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 128 ≤ i) (hi : i < 160) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[128]! = #[17, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4511#16) in m under profile as callerInstruction
      agrees (decoder #[17, 69])
  · have native : chunks[129]! = #[99, 135, 5, 24] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x18058763#32) in m under profile as callerInstruction
      agrees (decoder #[99, 135, 5, 24])
  · have native : chunks[130]! = #[58, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe03a#16) in m under profile as callerInstruction
      agrees (decoder #[58, 224])
  · have native : chunks[131]! = #[62, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe43e#16) in m under profile as callerInstruction
      agrees (decoder #[62, 228])
  · have native : chunks[132]! = #[66, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe842#16) in m under profile as callerInstruction
      agrees (decoder #[66, 232])
  · have native : chunks[133]! = #[70, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec46#16) in m under profile as callerInstruction
      agrees (decoder #[70, 236])
  · have native : chunks[134]! = #[23, 51, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00003317#32) in m under profile as callerInstruction
      agrees (decoder #[23, 51, 0, 0])
  · have native : chunks[135]! = #[19, 3, 67, 196] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xc4430313#32) in m under profile as callerInstruction
      agrees (decoder #[19, 3, 67, 196])
  · have native : chunks[136]! = #[131, 50, 3, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00033283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 3, 0])
  · have native : chunks[137]! = #[22, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 240])
  · have native : chunks[138]! = #[131, 50, 131, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00833283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 131, 0])
  · have native : chunks[139]! = #[22, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 244])
  · have native : chunks[140]! = #[131, 50, 3, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01033283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 3, 1])
  · have native : chunks[141]! = #[22, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 248])
  · have native : chunks[142]! = #[131, 50, 131, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01833283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 131, 1])
  · have native : chunks[143]! = #[22, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 252])
  · have native : chunks[144]! = #[131, 50, 3, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02033283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 3, 2])
  · have native : chunks[145]! = #[150, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe096#16) in m under profile as callerInstruction
      agrees (decoder #[150, 224])
  · have native : chunks[146]! = #[131, 50, 131, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02833283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 131, 2])
  · have native : chunks[147]! = #[150, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe496#16) in m under profile as callerInstruction
      agrees (decoder #[150, 228])
  · have native : chunks[148]! = #[131, 50, 3, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03033283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 3, 3])
  · have native : chunks[149]! = #[150, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe896#16) in m under profile as callerInstruction
      agrees (decoder #[150, 232])
  · have native : chunks[150]! = #[131, 50, 131, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03833283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 131, 3])
  · have native : chunks[151]! = #[150, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec96#16) in m under profile as callerInstruction
      agrees (decoder #[150, 236])
  · have native : chunks[152]! = #[23, 51, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00003317#32) in m under profile as callerInstruction
      agrees (decoder #[23, 51, 0, 0])
  · have native : chunks[153]! = #[19, 3, 195, 179] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xb3c30313#32) in m under profile as callerInstruction
      agrees (decoder #[19, 3, 195, 179])
  · have native : chunks[154]! = #[131, 50, 131, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02833283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 131, 2])
  · have native : chunks[155]! = #[150, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf096#16) in m under profile as callerInstruction
      agrees (decoder #[150, 240])
  · have native : chunks[156]! = #[131, 50, 3, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03033283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 3, 3])
  · have native : chunks[157]! = #[150, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf496#16) in m under profile as callerInstruction
      agrees (decoder #[150, 244])
  · have native : chunks[158]! = #[131, 50, 131, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03833283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 131, 3])
  · have native : chunks[159]! = #[150, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf896#16) in m under profile as callerInstruction
      agrees (decoder #[150, 248])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
