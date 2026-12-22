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

theorem userLift4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 128 ≤ i) (hi : i < 160) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[128]! = #[21, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4515#16) in m under profile as callerInstruction
      agrees (decoder #[21, 69])
  · have native : chunks[129]! = #[99, 130, 2, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x10028263#32) in m under profile as callerInstruction
      agrees (decoder #[99, 130, 2, 16])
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
  · have native : chunks[134]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[135]! = #[147, 133, 141, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x048d8593#32) in m under profile as callerInstruction
      agrees (decoder #[147, 133, 141, 4])
  · have native : chunks[136]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[137]! = #[166, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x86a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 134])
  · have native : chunks[138]! = #[239, 0, 80, 6] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x065000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 80, 6])
  · have native : chunks[139]! = #[38, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8526#16) in m under profile as callerInstruction
      agrees (decoder #[38, 133])
  · have native : chunks[140]! = #[166, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x85a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 133])
  · have native : chunks[141]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[142]! = #[20, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1014#16) in m under profile as callerInstruction
      agrees (decoder #[20, 16])
  · have native : chunks[143]! = #[239, 0, 144, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x059000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 144, 5])
  · have native : chunks[144]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[145]! = #[166, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x85a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 133])
  · have native : chunks[146]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[147]! = #[148, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 16])
  · have native : chunks[148]! = #[239, 0, 208, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04d000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 208, 4])
  · have native : chunks[149]! = #[136, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 16])
  · have native : chunks[150]! = #[151, 21, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001597#32) in m under profile as callerInstruction
      agrees (decoder #[151, 21, 0, 0])
  · have native : chunks[151]! = #[147, 133, 229, 251] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xfbe58593#32) in m under profile as callerInstruction
      agrees (decoder #[147, 133, 229, 251])
  · have native : chunks[152]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[153]! = #[20, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1014#16) in m under profile as callerInstruction
      agrees (decoder #[20, 16])
  · have native : chunks[154]! = #[239, 0, 176, 76] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x4cb000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 176, 76])
  · have native : chunks[155]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[156]! = #[151, 21, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001597#32) in m under profile as callerInstruction
      agrees (decoder #[151, 21, 0, 0])
  · have native : chunks[157]! = #[147, 133, 197, 254] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xfec58593#32) in m under profile as callerInstruction
      agrees (decoder #[147, 133, 197, 254])
  · have native : chunks[158]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[159]! = #[148, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 0])
  · contradiction

end Discv5.Init.RISCV64.Expand
