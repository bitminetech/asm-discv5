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

private abbrev chunks := (imagesAt 0).bytes (.affine .wrapper)
private abbrev decoder := (imagesAt 0).decoder (.affine .wrapper)

theorem userAffine1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 47) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[239, 0, 32, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x112000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 17])
  · have native : chunks[33]! = #[19, 5, 9, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02090513#32) in m under profile as callerInstruction
      agrees (decoder #[19, 5, 9, 2])
  · have native : chunks[34]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[35]! = #[86, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8656#16) in m under profile as callerInstruction
      agrees (decoder #[86, 134])
  · have native : chunks[36]! = #[147, 134, 4, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02048693#32) in m under profile as callerInstruction
      agrees (decoder #[147, 134, 4, 2])
  · have native : chunks[37]! = #[239, 0, 32, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x102000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 16])
  · have native : chunks[38]! = #[134, 112] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7086#16) in m under profile as callerInstruction
      agrees (decoder #[134, 112])
  · have native : chunks[39]! = #[38, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7426#16) in m under profile as callerInstruction
      agrees (decoder #[38, 116])
  · have native : chunks[40]! = #[198, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x74c6#16) in m under profile as callerInstruction
      agrees (decoder #[198, 116])
  · have native : chunks[41]! = #[102, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7966#16) in m under profile as callerInstruction
      agrees (decoder #[102, 121])
  · have native : chunks[42]! = #[138, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x698a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 105])
  · have native : chunks[43]! = #[42, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a2a#16) in m under profile as callerInstruction
      agrees (decoder #[42, 106])
  · have native : chunks[44]! = #[202, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6aca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 106])
  · have native : chunks[45]! = #[13, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x610d#16) in m under profile as callerInstruction
      agrees (decoder #[13, 97])
  · have native : chunks[46]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.Expand
