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

theorem userPower2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 85) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[35, 180, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 0])
  · have native : chunks[65]! = #[194, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72c2#16) in m under profile as callerInstruction
      agrees (decoder #[194, 114])
  · have native : chunks[66]! = #[35, 184, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 0])
  · have native : chunks[67]! = #[226, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 114])
  · have native : chunks[68]! = #[35, 188, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 0])
  · have native : chunks[69]! = #[1, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
      agrees (decoder #[1, 69])
  · have native : chunks[70]! = #[134, 112] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7086#16) in m under profile as callerInstruction
      agrees (decoder #[134, 112])
  · have native : chunks[71]! = #[38, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7426#16) in m under profile as callerInstruction
      agrees (decoder #[38, 116])
  · have native : chunks[72]! = #[198, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x74c6#16) in m under profile as callerInstruction
      agrees (decoder #[198, 116])
  · have native : chunks[73]! = #[102, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7966#16) in m under profile as callerInstruction
      agrees (decoder #[102, 121])
  · have native : chunks[74]! = #[138, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x698a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 105])
  · have native : chunks[75]! = #[42, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a2a#16) in m under profile as callerInstruction
      agrees (decoder #[42, 106])
  · have native : chunks[76]! = #[202, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6aca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 106])
  · have native : chunks[77]! = #[106, 107] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6b6a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 107])
  · have native : chunks[78]! = #[138, 123] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7b8a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 123])
  · have native : chunks[79]! = #[42, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7c2a#16) in m under profile as callerInstruction
      agrees (decoder #[42, 124])
  · have native : chunks[80]! = #[202, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7cca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 124])
  · have native : chunks[81]! = #[106, 125] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7d6a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 125])
  · have native : chunks[82]! = #[142, 109] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6d8e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 109])
  · have native : chunks[83]! = #[105, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6169#16) in m under profile as callerInstruction
      agrees (decoder #[105, 97])
  · have native : chunks[84]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.Expand
