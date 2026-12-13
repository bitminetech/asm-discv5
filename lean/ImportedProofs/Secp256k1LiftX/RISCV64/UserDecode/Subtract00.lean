import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (images 0).bytes .subtract
private abbrev decoder := (images 0).decoder .subtract
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 0 := by
  have native : chunks[0]! = #[131, 178, 5, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0005b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 5, 0])

private theorem decode1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 1 := by
  have native : chunks[1]! = #[131, 62, 6, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00063e83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 62, 6, 0])

private theorem decode2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 2 := by
  have native : chunks[2]! = #[51, 191, 210, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01d2bf33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 191, 210, 1])

private theorem decode3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 3 := by
  have native : chunks[3]! = #[179, 130, 210, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d282b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 130, 210, 65])

private theorem decode4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 4 := by
  have native : chunks[4]! = #[3, 179, 133, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0085b303#32) in m under profile as callerInstruction
    agrees (decoder #[3, 179, 133, 0])

private theorem decode5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 5 := by
  have native : chunks[5]! = #[131, 62, 134, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00863e83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 62, 134, 0])

private theorem decode6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 6 := by
  have native : chunks[6]! = #[179, 63, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01d33fb3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 63, 211, 1])

private theorem decode7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 7 := by
  have native : chunks[7]! = #[51, 3, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d30333#32) in m under profile as callerInstruction
    agrees (decoder #[51, 3, 211, 65])

private theorem decode8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 8 := by
  have native : chunks[8]! = #[51, 55, 227, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01e33733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 55, 227, 1])

private theorem decode9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 9 := by
  have native : chunks[9]! = #[51, 3, 227, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e30333#32) in m under profile as callerInstruction
    agrees (decoder #[51, 3, 227, 65])

private theorem decode10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 10 := by
  have native : chunks[10]! = #[51, 239, 239, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00efef33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 239, 239, 0])

private theorem decode11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 11 := by
  have native : chunks[11]! = #[131, 179, 5, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0105b383#32) in m under profile as callerInstruction
    agrees (decoder #[131, 179, 5, 1])

private theorem decode12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 12 := by
  have native : chunks[12]! = #[131, 62, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01063e83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 62, 6, 1])

private theorem decode13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 13 := by
  have native : chunks[13]! = #[179, 191, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01d3bfb3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 191, 211, 1])

private theorem decode14 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 14 := by
  have native : chunks[14]! = #[179, 131, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d383b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 131, 211, 65])

private theorem decode15 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 15 := by
  have native : chunks[15]! = #[51, 183, 227, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01e3b733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 183, 227, 1])

private theorem decode16 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 16 := by
  have native : chunks[16]! = #[179, 131, 227, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e383b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 131, 227, 65])

private theorem decode17 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 17 := by
  have native : chunks[17]! = #[51, 239, 239, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00efef33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 239, 239, 0])

private theorem decode18 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 18 := by
  have native : chunks[18]! = #[3, 190, 133, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0185be03#32) in m under profile as callerInstruction
    agrees (decoder #[3, 190, 133, 1])

private theorem decode19 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 19 := by
  have native : chunks[19]! = #[131, 62, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01863e83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 62, 134, 1])

def Subtract00Indexes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

theorem Subtract00Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Subtract00Indexes) : Certificate m i := by
  simp only [Subtract00Indexes, List.mem_cons, List.not_mem_nil] at member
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
