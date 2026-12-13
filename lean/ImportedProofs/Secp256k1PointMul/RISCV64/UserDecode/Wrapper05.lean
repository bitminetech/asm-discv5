import ImportedProofs.Secp256k1PointMul.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode80 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 80 := by
  have native : instructions[80]! = #[35, 176, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3b023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 176, 195, 1])

private theorem decode81 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 81 := by
  have native : instructions[81]! = #[33, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x321#16) in m under profile as callerInstruction
    agrees (decodeChunk #[33, 3])

private theorem decode82 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 82 := by
  have native : instructions[82]! = #[19, 15, 0, 6] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x6000f13#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 15, 0, 6])

private theorem decode83 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 83 := by
  have native : instructions[83]! = #[227, 111, 227, 253] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xfde36fe3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[227, 111, 227, 253])

private theorem decode84 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 84 := by
  have native : instructions[84]! = #[253, 25] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x19fd#16) in m under profile as callerInstruction
    agrees (decodeChunk #[253, 25])

private theorem decode85 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 85 := by
  have native : instructions[85]! = #[227, 214, 9, 250] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xfa09d6e3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[227, 214, 9, 250])

private theorem decode86 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 86 := by
  have native : instructions[86]! = #[130, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6282#16) in m under profile as callerInstruction
    agrees (decodeChunk #[130, 98])

private theorem decode87 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 87 := by
  have native : instructions[87]! = #[35, 176, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54b023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 176, 84, 0])

private theorem decode88 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 88 := by
  have native : instructions[88]! = #[162, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 98])

private theorem decode89 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 89 := by
  have native : instructions[89]! = #[35, 180, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54b423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 180, 84, 0])

private theorem decode90 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 90 := by
  have native : instructions[90]! = #[194, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62c2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[194, 98])

private theorem decode91 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 91 := by
  have native : instructions[91]! = #[35, 184, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54b823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 184, 84, 0])

private theorem decode92 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 92 := by
  have native : instructions[92]! = #[226, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62e2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[226, 98])

private theorem decode93 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 93 := by
  have native : instructions[93]! = #[35, 188, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54bc23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 188, 84, 0])

private theorem decode94 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 94 := by
  have native : instructions[94]! = #[130, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7282#16) in m under profile as callerInstruction
    agrees (decodeChunk #[130, 114])

private theorem decode95 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 95 := by
  have native : instructions[95]! = #[35, 176, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x254b023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 176, 84, 2])

def Wrapper05Indexes : List Nat := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

theorem Wrapper05Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper05Indexes) : Certificate m i := by
  simp only [Wrapper05Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode80 m profile
  · exact decode81 m profile
  · exact decode82 m profile
  · exact decode83 m profile
  · exact decode84 m profile
  · exact decode85 m profile
  · exact decode86 m profile
  · exact decode87 m profile
  · exact decode88 m profile
  · exact decode89 m profile
  · exact decode90 m profile
  · exact decode91 m profile
  · exact decode92 m profile
  · exact decode93 m profile
  · exact decode94 m profile
  · exact decode95 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointMul.RISCV64
