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

private abbrev chunks := (imagesAt 0).bytes (.multiply (.double .parent))
private abbrev decoder := (imagesAt 0).decoder (.multiply (.double .parent))

theorem keyDouble0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[101, 113] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7165#16) in m under profile as callerInstruction
      agrees (decoder #[101, 113])
  · have native : chunks[1]! = #[6, 242] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf206#16) in m under profile as callerInstruction
      agrees (decoder #[6, 242])
  · have native : chunks[2]! = #[34, 246] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf622#16) in m under profile as callerInstruction
      agrees (decoder #[34, 246])
  · have native : chunks[3]! = #[38, 250] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfa26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 250])
  · have native : chunks[4]! = #[74, 254] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfe4a#16) in m under profile as callerInstruction
      agrees (decoder #[74, 254])
  · have native : chunks[5]! = #[206, 226] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe2ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 226])
  · have native : chunks[6]! = #[210, 230] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe6d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 230])
  · have native : chunks[7]! = #[214, 234] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xead6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 234])
  · have native : chunks[8]! = #[218, 238] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xeeda#16) in m under profile as callerInstruction
      agrees (decoder #[218, 238])
  · have native : chunks[9]! = #[222, 242] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf2de#16) in m under profile as callerInstruction
      agrees (decoder #[222, 242])
  · have native : chunks[10]! = #[226, 246] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf6e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 246])
  · have native : chunks[11]! = #[230, 250] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfae6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 250])
  · have native : chunks[12]! = #[234, 254] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfeea#16) in m under profile as callerInstruction
      agrees (decoder #[234, 254])
  · have native : chunks[13]! = #[110, 227] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe36e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 227])
  · have native : chunks[14]! = #[174, 132] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x84ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 132])
  · have native : chunks[15]! = #[151, 29, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001d97#32) in m under profile as callerInstruction
      agrees (decoder #[151, 29, 0, 0])
  · have native : chunks[16]! = #[147, 141, 173, 148] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x94ad8d93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 141, 173, 148])
  · have native : chunks[17]! = #[23, 29, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001d17#32) in m under profile as callerInstruction
      agrees (decoder #[23, 29, 0, 0])
  · have native : chunks[18]! = #[19, 13, 45, 165] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xa52d0d13#32) in m under profile as callerInstruction
      agrees (decoder #[19, 13, 45, 165])
  · have native : chunks[19]! = #[131, 50, 5, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 0])
  · have native : chunks[20]! = #[22, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 224])
  · have native : chunks[21]! = #[131, 50, 133, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 0])
  · have native : chunks[22]! = #[22, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 228])
  · have native : chunks[23]! = #[131, 50, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 1])
  · have native : chunks[24]! = #[22, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 232])
  · have native : chunks[25]! = #[131, 50, 133, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 1])
  · have native : chunks[26]! = #[22, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 236])
  · have native : chunks[27]! = #[131, 50, 5, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 2])
  · have native : chunks[28]! = #[22, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 240])
  · have native : chunks[29]! = #[131, 50, 133, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 2])
  · have native : chunks[30]! = #[22, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 244])
  · have native : chunks[31]! = #[131, 50, 5, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 3])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
