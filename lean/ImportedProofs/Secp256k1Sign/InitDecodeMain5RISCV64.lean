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

private abbrev chunks := (imagesAt 0).bytes .main
private abbrev decoder := (imagesAt 0).decoder .main

theorem userMain5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 160 ≤ i) (hi : i < 175) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[160]! = #[138, 112] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x708a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 112])
  · have native : chunks[161]! = #[42, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x742a#16) in m under profile as callerInstruction
      agrees (decoder #[42, 116])
  · have native : chunks[162]! = #[202, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x74ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 116])
  · have native : chunks[163]! = #[106, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x796a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 121])
  · have native : chunks[164]! = #[142, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x698e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 105])
  · have native : chunks[165]! = #[46, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a2e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 106])
  · have native : chunks[166]! = #[206, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6ace#16) in m under profile as callerInstruction
      agrees (decoder #[206, 106])
  · have native : chunks[167]! = #[110, 107] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6b6e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 107])
  · have native : chunks[168]! = #[142, 123] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7b8e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 123])
  · have native : chunks[169]! = #[46, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7c2e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 124])
  · have native : chunks[170]! = #[206, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7cce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 124])
  · have native : chunks[171]! = #[110, 125] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7d6e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 125])
  · have native : chunks[172]! = #[146, 109] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6d92#16) in m under profile as callerInstruction
      agrees (decoder #[146, 109])
  · have native : chunks[173]! = #[81, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6151#16) in m under profile as callerInstruction
      agrees (decoder #[81, 97])
  · have native : chunks[174]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.Expand
