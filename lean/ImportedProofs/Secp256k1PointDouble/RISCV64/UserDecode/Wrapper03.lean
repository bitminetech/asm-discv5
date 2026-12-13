import ImportedProofs.Secp256k1PointDouble.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : instructions[48]! = #[8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 2])

private theorem decode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : instructions[49]! = #[140, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 16])

private theorem decode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : instructions[50]! = #[144, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1090#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 16])

private theorem decode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : instructions[51]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : instructions[52]! = #[239, 0, 96, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x726000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 96, 114])

private theorem decode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 53 := by
  have native : instructions[53]! = #[8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 2])

private theorem decode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 54 := by
  have native : instructions[54]! = #[12, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x020c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 2])

private theorem decode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 55 := by
  have native : instructions[55]! = #[16, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0210#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 2])

private theorem decode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 56 := by
  have native : instructions[56]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 57 := by
  have native : instructions[57]! = #[239, 0, 160, 113] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x71a000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 160, 113])

private theorem decode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 58 := by
  have native : instructions[58]! = #[8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 2])

private theorem decode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 59 := by
  have native : instructions[59]! = #[12, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x020c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 2])

private theorem decode60 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 60 := by
  have native : instructions[60]! = #[16, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0210#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 2])

private theorem decode61 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 61 := by
  have native : instructions[61]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode62 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 62 := by
  have native : instructions[62]! = #[239, 0, 224, 112] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x70e000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 224, 112])

private theorem decode63 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 63 := by
  have native : instructions[63]! = #[8, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0108#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 1])

def Wrapper03Indexes : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem Wrapper03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper03Indexes) : Certificate m i := by
  simp only [Wrapper03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode48 m profile
  · exact decode49 m profile
  · exact decode50 m profile
  · exact decode51 m profile
  · exact decode52 m profile
  · exact decode53 m profile
  · exact decode54 m profile
  · exact decode55 m profile
  · exact decode56 m profile
  · exact decode57 m profile
  · exact decode58 m profile
  · exact decode59 m profile
  · exact decode60 m profile
  · exact decode61 m profile
  · exact decode62 m profile
  · exact decode63 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
