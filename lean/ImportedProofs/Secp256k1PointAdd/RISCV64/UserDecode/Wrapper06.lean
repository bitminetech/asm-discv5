import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode96 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 96 := by
  have native : instructions[96]! = #[239, 0, 32, 79] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x4f2000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 32, 79])

private theorem decode97 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 97 := by
  have native : instructions[97]! = #[136, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 2])

private theorem decode98 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 98 := by
  have native : instructions[98]! = #[140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x18c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 1])

private theorem decode99 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 99 := by
  have native : instructions[99]! = #[144, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1190#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 17])

private theorem decode100 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 100 := by
  have native : instructions[100]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode101 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 101 := by
  have native : instructions[101]! = #[239, 0, 112, 22] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x167000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 112, 22])

private theorem decode102 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 102 := by
  have native : instructions[102]! = #[8, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 18])

private theorem decode103 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 103 := by
  have native : instructions[103]! = #[12, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x120c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 18])

private theorem decode104 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 104 := by
  have native : instructions[104]! = #[144, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x290#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 2])

private theorem decode105 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 105 := by
  have native : instructions[105]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode106 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 106 := by
  have native : instructions[106]! = #[239, 0, 176, 36] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x24b000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 176, 36])

private theorem decode107 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 107 := by
  have native : instructions[107]! = #[136, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 2])

private theorem decode108 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 108 := by
  have native : instructions[108]! = #[12, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 16])

private theorem decode109 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 109 := by
  have native : instructions[109]! = #[144, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x90#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 0])

private theorem decode110 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 110 := by
  have native : instructions[110]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode111 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 111 := by
  have native : instructions[111]! = #[239, 0, 240, 20] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x14f000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 240, 20])

def Wrapper06Indexes : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]

theorem Wrapper06Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper06Indexes) : Certificate m i := by
  simp only [Wrapper06Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode96 m profile
  · exact decode97 m profile
  · exact decode98 m profile
  · exact decode99 m profile
  · exact decode100 m profile
  · exact decode101 m profile
  · exact decode102 m profile
  · exact decode103 m profile
  · exact decode104 m profile
  · exact decode105 m profile
  · exact decode106 m profile
  · exact decode107 m profile
  · exact decode108 m profile
  · exact decode109 m profile
  · exact decode110 m profile
  · exact decode111 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
