import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode96 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 96 := by
  have native : instructions[96]! = #[131, 207, 212, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d4cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 212, 1])

private theorem decode97 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 97 := by
  have native : instructions[97]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode98 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 98 := by
  have native : instructions[98]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode99 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 99 := by
  have native : instructions[99]! = #[131, 207, 228, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e4cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 228, 1])

private theorem decode100 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 100 := by
  have native : instructions[100]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode101 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 101 := by
  have native : instructions[101]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode102 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 102 := by
  have native : instructions[102]! = #[131, 207, 244, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f4cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 244, 1])

private theorem decode103 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 103 := by
  have native : instructions[103]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode104 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 104 := by
  have native : instructions[104]! = #[23, 63, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f17#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 63, 0, 0])

private theorem decode105 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 105 := by
  have native : instructions[105]! = #[19, 15, 143, 196] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc48f0f13#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 15, 143, 196])

private theorem decode106 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 106 := by
  have native : instructions[106]! = #[3, 51, 15, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 15, 0])

private theorem decode107 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 107 := by
  have native : instructions[107]! = #[179, 50, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x6732b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 50, 103, 0])

private theorem decode108 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 108 := by
  have native : instructions[108]! = #[3, 51, 143, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8f3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 143, 0])

private theorem decode109 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 109 := by
  have native : instructions[109]! = #[179, 179, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x67b3b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 179, 103, 0])

private theorem decode110 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 110 := by
  have native : instructions[110]! = #[51, 142, 103, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40678e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 142, 103, 64])

private theorem decode111 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 111 := by
  have native : instructions[111]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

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

end Discv5.Imported.Secp256k1PublicKey.RISCV64
