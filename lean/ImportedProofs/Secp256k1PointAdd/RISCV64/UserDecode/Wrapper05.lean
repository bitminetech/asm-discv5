import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode80 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 80 := by
  have native : instructions[80]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode81 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 81 := by
  have native : instructions[81]! = #[239, 0, 96, 81] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x516000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 96, 81])

private theorem decode82 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 82 := by
  have native : instructions[82]! = #[8, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 18])

private theorem decode83 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 83 := by
  have native : instructions[83]! = #[138, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[138, 133])

private theorem decode84 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 84 := by
  have native : instructions[84]! = #[16, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1010#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 16])

private theorem decode85 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 85 := by
  have native : instructions[85]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode86 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 86 := by
  have native : instructions[86]! = #[239, 0, 176, 24] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x18b000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 176, 24])

private theorem decode87 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 87 := by
  have native : instructions[87]! = #[136, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 2])

private theorem decode88 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 88 := by
  have native : instructions[88]! = #[140, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 16])

private theorem decode89 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 89 := by
  have native : instructions[89]! = #[16, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x110#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 1])

private theorem decode90 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 90 := by
  have native : instructions[90]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode91 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 91 := by
  have native : instructions[91]! = #[239, 0, 240, 23] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x17f000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 240, 23])

private theorem decode92 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 92 := by
  have native : instructions[92]! = #[8, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 18])

private theorem decode93 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 93 := by
  have native : instructions[93]! = #[12, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x120c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 18])

private theorem decode94 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 94 := by
  have native : instructions[94]! = #[144, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x290#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 2])

private theorem decode95 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 95 := by
  have native : instructions[95]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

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

end Discv5.Imported.Secp256k1PointAdd.RISCV64
