import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .exponentiate
private abbrev decoder := (familyAt 0).decoder .exponentiate
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode60 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 60 := by
  have native : chunks[60]! = #[35, 188, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0054bc23#32) in m under profile as callerInstruction
    agrees (decoder #[35, 188, 84, 0])

private theorem decode61 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 61 := by
  have native : chunks[61]! = #[134, 96] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6086#16) in m under profile as callerInstruction
    agrees (decoder #[134, 96])

private theorem decode62 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 62 := by
  have native : chunks[62]! = #[38, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6426#16) in m under profile as callerInstruction
    agrees (decoder #[38, 100])

private theorem decode63 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 63 := by
  have native : chunks[63]! = #[198, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x64c6#16) in m under profile as callerInstruction
    agrees (decoder #[198, 100])

private theorem decode64 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 64 := by
  have native : chunks[64]! = #[102, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6966#16) in m under profile as callerInstruction
    agrees (decoder #[102, 105])

private theorem decode65 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 65 := by
  have native : chunks[65]! = #[134, 121] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7986#16) in m under profile as callerInstruction
    agrees (decoder #[134, 121])

private theorem decode66 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 66 := by
  have native : chunks[66]! = #[38, 122] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 122])

private theorem decode67 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 67 := by
  have native : chunks[67]! = #[198, 122] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7ac6#16) in m under profile as callerInstruction
    agrees (decoder #[198, 122])

private theorem decode68 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 68 := by
  have native : chunks[68]! = #[102, 123] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7b66#16) in m under profile as callerInstruction
    agrees (decoder #[102, 123])

private theorem decode69 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 69 := by
  have native : chunks[69]! = #[138, 107] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6b8a#16) in m under profile as callerInstruction
    agrees (decoder #[138, 107])

private theorem decode70 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 70 := by
  have native : chunks[70]! = #[42, 108] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6c2a#16) in m under profile as callerInstruction
    agrees (decoder #[42, 108])

private theorem decode71 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 71 := by
  have native : chunks[71]! = #[202, 108] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6cca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 108])

private theorem decode72 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 72 := by
  have native : chunks[72]! = #[106, 109] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6d6a#16) in m under profile as callerInstruction
    agrees (decoder #[106, 109])

private theorem decode73 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 73 := by
  have native : chunks[73]! = #[138, 125] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7d8a#16) in m under profile as callerInstruction
    agrees (decoder #[138, 125])

private theorem decode74 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 74 := by
  have native : chunks[74]! = #[77, 97] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x614d#16) in m under profile as callerInstruction
    agrees (decoder #[77, 97])

private theorem decode75 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 75 := by
  have native : chunks[75]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decoder #[130, 128])

def Power03Indexes : List Nat := [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75]

theorem Power03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Power03Indexes) : Certificate m i := by
  simp only [Power03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode60 m profile
  · exact decode61 m profile
  · exact decode62 m profile
  · exact decode63 m profile
  · exact decode64 m profile
  · exact decode65 m profile
  · exact decode66 m profile
  · exact decode67 m profile
  · exact decode68 m profile
  · exact decode69 m profile
  · exact decode70 m profile
  · exact decode71 m profile
  · exact decode72 m profile
  · exact decode73 m profile
  · exact decode74 m profile
  · exact decode75 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
