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

theorem userLift7 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 224 ≤ i) (hi : i < 238) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[224]! = #[46, 100] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x642e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 100])
  · have native : chunks[225]! = #[206, 100] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x64ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 100])
  · have native : chunks[226]! = #[110, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x696e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 105])
  · have native : chunks[227]! = #[142, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x798e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 121])
  · have native : chunks[228]! = #[46, 122] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7a2e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 122])
  · have native : chunks[229]! = #[206, 122] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7ace#16) in m under profile as callerInstruction
      agrees (decoder #[206, 122])
  · have native : chunks[230]! = #[110, 123] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7b6e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 123])
  · have native : chunks[231]! = #[146, 107] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6b92#16) in m under profile as callerInstruction
      agrees (decoder #[146, 107])
  · have native : chunks[232]! = #[50, 108] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6c32#16) in m under profile as callerInstruction
      agrees (decoder #[50, 108])
  · have native : chunks[233]! = #[210, 108] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6cd2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 108])
  · have native : chunks[234]! = #[114, 109] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6d72#16) in m under profile as callerInstruction
      agrees (decoder #[114, 109])
  · have native : chunks[235]! = #[146, 125] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7d92#16) in m under profile as callerInstruction
      agrees (decoder #[146, 125])
  · have native : chunks[236]! = #[85, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6155#16) in m under profile as callerInstruction
      agrees (decoder #[85, 97])
  · have native : chunks[237]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.Expand
