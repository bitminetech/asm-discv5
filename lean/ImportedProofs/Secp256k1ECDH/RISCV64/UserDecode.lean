import ImportedProofs.Secp256k1ECDH.RISCV64.Code
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserDecode

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Secp256k1PublicKey.RISCV64 (callerInstruction decodeChunk)

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

/-- Reuse a User-mode decode only after checking equality of the entire byte
slice and proving that the matching instruction belongs to both routines. -/
private theorem shared (m : RegisterMachine) (profile : UserDecodeProfile m)
    (start other count i : Nat) (inside : start ≤ i ∧ i < start + count)
    (fits : other + count ≤ Secp256k1PublicKey.RISCV64.instructions.length)
    (bytes : (instructions.drop start).take count =
      (Secp256k1PublicKey.RISCV64.instructions.drop other).take count) : Certificate m i := by
  have eq := congrArg (fun chunks : List (Array UInt8) => chunks[i - start]?) bytes
  simp only [List.getElem?_take, if_pos (show i - start < count by omega), List.getElem?_drop,
    Nat.add_sub_of_le inside.1] at eq
  have h := Secp256k1PublicKey.RISCV64.wrapper_user_decode m profile (other + (i - start)) (by omega)
  unfold Certificate ChunkImageDecodeAt
  unfold ChunkImageDecodeAt at h
  simp only [List.getElem!_eq_getElem?_getD, eq] at h ⊢
  exact h

private theorem decode14 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 14 := by
  have native : instructions[14]! = #[174, 132] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x84ae#16) in m under profile as callerInstruction
    agrees (decodeChunk #[174, 132])

private theorem decode15 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 15 := by
  have native : instructions[15]! = #[50, 137] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8932#16) in m under profile as callerInstruction
    agrees (decodeChunk #[50, 137])

private theorem decode16 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 16 := by
  have native : instructions[16]! = #[170, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x85aa#16) in m under profile as callerInstruction
    agrees (decodeChunk #[170, 133])

private theorem decode17 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 17 := by
  have native : instructions[17]! = #[8, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 16])

private theorem decode18 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 18 := by
  have native : instructions[18]! = #[239, 16, 192, 108] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x6cc010ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 16, 192, 108])

private theorem decode19 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 19 := by
  have native : instructions[19]! = #[99, 18, 5, 44] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2c051263#32) in m under profile as callerInstruction
    agrees (decodeChunk #[99, 18, 5, 44])

private theorem decode108 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 108 := by
  have native : instructions[108]! = #[23, 47, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00002f17#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 47, 0, 0])

private theorem decode109 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 109 := by
  have native : instructions[109]! = #[19, 15, 207, 102] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x66cf0f13#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 15, 207, 102])

private theorem decode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 133 := by
  have native : instructions[133]! = #[99, 139, 2, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x12028b63#32) in m under profile as callerInstruction
    agrees (decodeChunk #[99, 139, 2, 18])

private theorem decode141 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 141 := by
  have native : instructions[141]! = #[239, 16, 128, 127] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x7f8010ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 16, 128, 127])

private theorem decode142 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 142 := by
  have native : instructions[142]! = #[136, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1188#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 17])

private theorem decode143 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 143 := by
  have native : instructions[143]! = #[12, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x010c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 1])

private theorem decode144 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 144 := by
  have native : instructions[144]! = #[239, 16, 16, 94] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e1010ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 16, 16, 94])

theorem wrapper_user_decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < instructions.length) :
    ChunkImageDecodeAt callerInstruction decodeChunk instructions m i := by
  rw [show instructions.length = 233 by decide +kernel] at bound
  by_cases h0 : i < 14
  · exact shared m profile 0 0 14 i (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h14 : i < 15
  · rw [show i = 14 by omega]
    exact decode14 m profile
  by_cases h15 : i < 16
  · rw [show i = 15 by omega]
    exact decode15 m profile
  by_cases h16 : i < 17
  · rw [show i = 16 by omega]
    exact decode16 m profile
  by_cases h17 : i < 18
  · rw [show i = 17 by omega]
    exact decode17 m profile
  by_cases h18 : i < 19
  · rw [show i = 18 by omega]
    exact decode18 m profile
  by_cases h19 : i < 20
  · rw [show i = 19 by omega]
    exact decode19 m profile
  by_cases h20 : i < 108
  · exact shared m profile 20 16 88 i (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h108 : i < 109
  · rw [show i = 108 by omega]
    exact decode108 m profile
  by_cases h109 : i < 110
  · rw [show i = 109 by omega]
    exact decode109 m profile
  by_cases h110 : i < 133
  · exact shared m profile 110 106 23 i (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h133 : i < 134
  · rw [show i = 133 by omega]
    exact decode133 m profile
  by_cases h134 : i < 138
  · exact shared m profile 134 130 4 i (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h138 : i < 141
  · exact shared m profile 138 162 3 i (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h141 : i < 142
  · rw [show i = 141 by omega]
    exact decode141 m profile
  by_cases h142 : i < 143
  · rw [show i = 142 by omega]
    exact decode142 m profile
  by_cases h143 : i < 144
  · rw [show i = 143 by omega]
    exact decode143 m profile
  by_cases h144 : i < 145
  · rw [show i = 144 by omega]
    exact decode144 m profile
  exact shared m profile 145 169 88 i (by omega) (by decide +kernel) (by decide +kernel)

end Discv5.Imported.Secp256k1ECDH.RISCV64
