import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (images 0).bytes .lift
private abbrev decoder := (images 0).decoder .lift
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 0 := by
  have native : chunks[0]! = #[105, 113] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7169#16) in m under profile as callerInstruction
    agrees (decoder #[105, 113])

private theorem decode1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 1 := by
  have native : chunks[1]! = #[134, 225] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe186#16) in m under profile as callerInstruction
    agrees (decoder #[134, 225])

private theorem decode2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 2 := by
  have native : chunks[2]! = #[162, 229] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe5a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 229])

private theorem decode3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 3 := by
  have native : chunks[3]! = #[166, 233] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe9a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 233])

private theorem decode4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 4 := by
  have native : chunks[4]! = #[202, 237] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xedca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 237])

private theorem decode5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 5 := by
  have native : chunks[5]! = #[206, 241] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf1ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 241])

private theorem decode6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 6 := by
  have native : chunks[6]! = #[210, 245] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf5d2#16) in m under profile as callerInstruction
    agrees (decoder #[210, 245])

private theorem decode7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 7 := by
  have native : chunks[7]! = #[214, 249] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf9d6#16) in m under profile as callerInstruction
    agrees (decoder #[214, 249])

private theorem decode8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 8 := by
  have native : chunks[8]! = #[218, 253] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfdda#16) in m under profile as callerInstruction
    agrees (decoder #[218, 253])

private theorem decode9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 9 := by
  have native : chunks[9]! = #[94, 226] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe25e#16) in m under profile as callerInstruction
    agrees (decoder #[94, 226])

private theorem decode10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 10 := by
  have native : chunks[10]! = #[98, 230] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe662#16) in m under profile as callerInstruction
    agrees (decoder #[98, 230])

private theorem decode11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 11 := by
  have native : chunks[11]! = #[102, 234] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xea66#16) in m under profile as callerInstruction
    agrees (decoder #[102, 234])

private theorem decode12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 12 := by
  have native : chunks[12]! = #[106, 238] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xee6a#16) in m under profile as callerInstruction
    agrees (decoder #[106, 238])

private theorem decode13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 13 := by
  have native : chunks[13]! = #[110, 242] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf26e#16) in m under profile as callerInstruction
    agrees (decoder #[110, 242])

private theorem decode14 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 14 := by
  have native : chunks[14]! = #[170, 132] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x84aa#16) in m under profile as callerInstruction
    agrees (decoder #[170, 132])

private theorem decode15 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 15 := by
  have native : chunks[15]! = #[46, 137] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x892e#16) in m under profile as callerInstruction
    agrees (decoder #[46, 137])

private theorem decode16 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 16 := by
  have native : chunks[16]! = #[151, 29, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00001d97#32) in m under profile as callerInstruction
    agrees (decoder #[151, 29, 0, 0])

private theorem decode17 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 17 := by
  have native : chunks[17]! = #[147, 141, 141, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x048d8d93#32) in m under profile as callerInstruction
    agrees (decoder #[147, 141, 141, 4])

private theorem decode18 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 18 := by
  have native : chunks[18]! = #[21, 69] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4515#16) in m under profile as callerInstruction
    agrees (decoder #[21, 69])

private theorem decode19 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 19 := by
  have native : chunks[19]! = #[131, 73, 9, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00094983#32) in m under profile as callerInstruction
    agrees (decoder #[131, 73, 9, 0])

def Lift00Indexes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

theorem Lift00Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift00Indexes) : Certificate m i := by
  simp only [Lift00Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode0 m profile
  · exact decode1 m profile
  · exact decode2 m profile
  · exact decode3 m profile
  · exact decode4 m profile
  · exact decode5 m profile
  · exact decode6 m profile
  · exact decode7 m profile
  · exact decode8 m profile
  · exact decode9 m profile
  · exact decode10 m profile
  · exact decode11 m profile
  · exact decode12 m profile
  · exact decode13 m profile
  · exact decode14 m profile
  · exact decode15 m profile
  · exact decode16 m profile
  · exact decode17 m profile
  · exact decode18 m profile
  · exact decode19 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
