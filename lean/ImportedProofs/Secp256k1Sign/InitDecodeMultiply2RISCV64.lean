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

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .mul))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .mul))

theorem userMultiply2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 96) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[179, 185, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 50, 1])
  · have native : chunks[65]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[66]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[67]! = #[132, 102] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6684#16) in m under profile as callerInstruction
      agrees (decoder #[132, 102])
  · have native : chunks[68]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[69]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[70]! = #[38, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
      agrees (decoder #[38, 147])
  · have native : chunks[71]! = #[179, 52, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009334b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 147, 0])
  · have native : chunks[72]! = #[78, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 147])
  · have native : chunks[73]! = #[179, 57, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013339b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 51, 1])
  · have native : chunks[74]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[75]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[76]! = #[132, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a84#16) in m under profile as callerInstruction
      agrees (decoder #[132, 106])
  · have native : chunks[77]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[78]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[79]! = #[166, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 147])
  · have native : chunks[80]! = #[179, 180, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0093b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 147, 0])
  · have native : chunks[81]! = #[206, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 147])
  · have native : chunks[82]! = #[179, 185, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0133b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 51, 1])
  · have native : chunks[83]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[84]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[85]! = #[132, 110] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6e84#16) in m under profile as callerInstruction
      agrees (decoder #[132, 110])
  · have native : chunks[86]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[87]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[88]! = #[38, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 158])
  · have native : chunks[89]! = #[179, 52, 158, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009e34b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 158, 0])
  · have native : chunks[90]! = #[78, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 158])
  · have native : chunks[91]! = #[179, 57, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013e39b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 62, 1])
  · have native : chunks[92]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[93]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[94]! = #[206, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
      agrees (decoder #[206, 158])
  · have native : chunks[95]! = #[179, 180, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013eb4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 62, 1])
  · contradiction

end Discv5.Init.RISCV64.Expand
