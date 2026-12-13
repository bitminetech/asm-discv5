import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 32 := by
  have native : instructions[32]! = #[22, 248] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 248])

private theorem decode33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 33 := by
  have native : instructions[33]! = #[131, 178, 133, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x385b283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 133, 3])

private theorem decode34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 34 := by
  have native : instructions[34]! = #[22, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 252])

private theorem decode35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 35 := by
  have native : instructions[35]! = #[131, 178, 5, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x405b283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 5, 4])

private theorem decode36 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 36 := by
  have native : instructions[36]! = #[150, 224] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe096#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 224])

private theorem decode37 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 37 := by
  have native : instructions[37]! = #[131, 178, 133, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x485b283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 133, 4])

private theorem decode38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 38 := by
  have native : instructions[38]! = #[150, 228] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe496#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 228])

private theorem decode39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 39 := by
  have native : instructions[39]! = #[131, 178, 5, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x505b283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 5, 5])

private theorem decode40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 40 := by
  have native : instructions[40]! = #[150, 232] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe896#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 232])

private theorem decode41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 41 := by
  have native : instructions[41]! = #[131, 178, 133, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x585b283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 133, 5])

private theorem decode42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 42 := by
  have native : instructions[42]! = #[150, 236] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xec96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 236])

private theorem decode43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 43 := by
  have native : instructions[43]! = #[131, 50, 6, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x63283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 0])

private theorem decode44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 44 := by
  have native : instructions[44]! = #[150, 240] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf096#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 240])

private theorem decode45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 45 := by
  have native : instructions[45]! = #[131, 50, 134, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 0])

private theorem decode46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 46 := by
  have native : instructions[46]! = #[150, 244] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf496#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 244])

private theorem decode47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 47 := by
  have native : instructions[47]! = #[131, 50, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 1])

def Wrapper02Indexes : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem Wrapper02Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper02Indexes) : Certificate m i := by
  simp only [Wrapper02Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode32 m profile
  · exact decode33 m profile
  · exact decode34 m profile
  · exact decode35 m profile
  · exact decode36 m profile
  · exact decode37 m profile
  · exact decode38 m profile
  · exact decode39 m profile
  · exact decode40 m profile
  · exact decode41 m profile
  · exact decode42 m profile
  · exact decode43 m profile
  · exact decode44 m profile
  · exact decode45 m profile
  · exact decode46 m profile
  · exact decode47 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
