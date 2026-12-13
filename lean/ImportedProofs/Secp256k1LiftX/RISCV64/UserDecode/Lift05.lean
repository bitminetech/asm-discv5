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

private theorem decode100 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 100 := by
  have native : chunks[100]! = #[131, 79, 217, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01d94f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 217, 1])

private theorem decode101 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 101 := by
  have native : chunks[101]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 247, 1])

private theorem decode102 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 102 := by
  have native : chunks[102]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
    agrees (decoder #[34, 7])

private theorem decode103 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 103 := by
  have native : chunks[103]! = #[131, 79, 233, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01e94f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 233, 1])

private theorem decode104 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 104 := by
  have native : chunks[104]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 247, 1])

private theorem decode105 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 105 := by
  have native : chunks[105]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
    agrees (decoder #[34, 7])

private theorem decode106 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 106 := by
  have native : chunks[106]! = #[131, 79, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f94f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 249, 1])

private theorem decode107 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 107 := by
  have native : chunks[107]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 247, 1])

private theorem decode108 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 108 := by
  have native : chunks[108]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
    agrees (decoder #[34, 7])

private theorem decode109 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 109 := by
  have native : chunks[109]! = #[131, 79, 9, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x02094f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 9, 2])

private theorem decode110 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 110 := by
  have native : chunks[110]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 247, 1])

private theorem decode111 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 111 := by
  have native : chunks[111]! = #[3, 179, 13, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x000db303#32) in m under profile as callerInstruction
    agrees (decoder #[3, 179, 13, 0])

private theorem decode112 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 112 := by
  have native : chunks[112]! = #[179, 50, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x006732b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 50, 103, 0])

private theorem decode113 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 113 := by
  have native : chunks[113]! = #[3, 179, 141, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x008db303#32) in m under profile as callerInstruction
    agrees (decoder #[3, 179, 141, 0])

private theorem decode114 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 114 := by
  have native : chunks[114]! = #[179, 179, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0067b3b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 179, 103, 0])

private theorem decode115 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 115 := by
  have native : chunks[115]! = #[51, 142, 103, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40678e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 142, 103, 64])

private theorem decode116 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 116 := by
  have native : chunks[116]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x005e3e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 62, 94, 0])

private theorem decode117 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 117 := by
  have native : chunks[117]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01c3e2b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 226, 195, 1])

private theorem decode118 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 118 := by
  have native : chunks[118]! = #[3, 179, 13, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x010db303#32) in m under profile as callerInstruction
    agrees (decoder #[3, 179, 13, 1])

private theorem decode119 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 119 := by
  have native : chunks[119]! = #[179, 51, 104, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x006833b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 51, 104, 0])

def Lift05Indexes : List Nat := [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119]

theorem Lift05Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift05Indexes) : Certificate m i := by
  simp only [Lift05Indexes, List.mem_cons, List.not_mem_nil] at member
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

end Discv5.Imported.Secp256k1LiftX.RISCV64
