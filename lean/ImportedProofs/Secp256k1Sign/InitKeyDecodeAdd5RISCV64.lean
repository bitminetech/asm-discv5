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

private abbrev chunks := (imagesAt 0).bytes (.multiply (.add .parent))
private abbrev decoder := (imagesAt 0).decoder (.multiply (.add .parent))

theorem keyAdd5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 160 ≤ i) (hi : i < 192) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[160]! = #[148, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 18])
  · have native : chunks[161]! = #[239, 0, 112, 13] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0d7000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 112, 13])
  · have native : chunks[162]! = #[136, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1288#16) in m under profile as callerInstruction
      agrees (decoder #[136, 18])
  · have native : chunks[163]! = #[140, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x018c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 1])
  · have native : chunks[164]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[165]! = #[20, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1114#16) in m under profile as callerInstruction
      agrees (decoder #[20, 17])
  · have native : chunks[166]! = #[239, 0, 176, 12] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0cb000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 176, 12])
  · have native : chunks[167]! = #[106, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x856a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 133])
  · have native : chunks[168]! = #[12, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x020c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 2])
  · have native : chunks[169]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[170]! = #[138, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x868a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 134])
  · have native : chunks[171]! = #[239, 0, 224, 66] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x42e000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 66])
  · have native : chunks[172]! = #[136, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 17])
  · have native : chunks[173]! = #[138, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 133])
  · have native : chunks[174]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[175]! = #[148, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 18])
  · have native : chunks[176]! = #[239, 0, 48, 11] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0b3000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 48, 11])
  · have native : chunks[177]! = #[136, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 17])
  · have native : chunks[178]! = #[138, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 133])
  · have native : chunks[179]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[180]! = #[20, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0314#16) in m under profile as callerInstruction
      agrees (decoder #[20, 3])
  · have native : chunks[181]! = #[239, 0, 112, 25] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x197000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 112, 25])
  · have native : chunks[182]! = #[106, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x856a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 133])
  · have native : chunks[183]! = #[140, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x028c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 2])
  · have native : chunks[184]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[185]! = #[20, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1014#16) in m under profile as callerInstruction
      agrees (decoder #[20, 16])
  · have native : chunks[186]! = #[239, 0, 160, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40a000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 64])
  · have native : chunks[187]! = #[8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 1])
  · have native : chunks[188]! = #[12, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 16])
  · have native : chunks[189]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[190]! = #[20, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 18])
  · have native : chunks[191]! = #[239, 0, 224, 63] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x3fe000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 63])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
