import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .multiply
private abbrev decoder := (familyAt 0).decoder .multiply
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode100 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 100 := by
  have native : chunks[100]! = #[51, 57, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f73933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 247, 3])

private theorem decode101 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 101 := by
  have native : chunks[101]! = #[166, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 146])

private theorem decode102 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 102 := by
  have native : chunks[102]! = #[179, 180, 146, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x92b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 146, 0])

private theorem decode103 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 103 := by
  have native : chunks[103]! = #[206, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 146])

private theorem decode104 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 104 := by
  have native : chunks[104]! = #[179, 185, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x132b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 50, 1])

private theorem decode105 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 105 := by
  have native : chunks[105]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode106 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 106 := by
  have native : chunks[106]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode107 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 107 := by
  have native : chunks[107]! = #[179, 132, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f784b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 132, 247, 3])

private theorem decode108 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 108 := by
  have native : chunks[108]! = #[51, 185, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f7b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 247, 3])

private theorem decode109 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 109 := by
  have native : chunks[109]! = #[38, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
    agrees (decoder #[38, 147])

private theorem decode110 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 110 := by
  have native : chunks[110]! = #[179, 52, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9334b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 147, 0])

private theorem decode111 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 111 := by
  have native : chunks[111]! = #[78, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 147])

private theorem decode112 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 112 := by
  have native : chunks[112]! = #[179, 57, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13339b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 51, 1])

private theorem decode113 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 113 := by
  have native : chunks[113]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode114 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 114 := by
  have native : chunks[114]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode115 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 115 := by
  have native : chunks[115]! = #[179, 4, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f804b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 248, 3])

private theorem decode116 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 116 := by
  have native : chunks[116]! = #[51, 57, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f83933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 248, 3])

private theorem decode117 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 117 := by
  have native : chunks[117]! = #[166, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 147])

private theorem decode118 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 118 := by
  have native : chunks[118]! = #[179, 180, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x93b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 147, 0])

private theorem decode119 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 119 := by
  have native : chunks[119]! = #[206, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 147])

def Product05Indexes : List Nat := [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119]

theorem Product05Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product05Indexes) : Certificate m i := by
  simp only [Product05Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact decode112 m profile
  · exact decode113 m profile
  · exact decode114 m profile
  · exact decode115 m profile
  · exact decode116 m profile
  · exact decode117 m profile
  · exact decode118 m profile
  · exact decode119 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
