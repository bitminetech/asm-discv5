import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (images 0).bytes .add
private abbrev decoder := (images 0).decoder .add
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode60 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 60 := by
  have native : chunks[60]! = #[35, 48, 85, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00553023#32) in m under profile as callerInstruction
    agrees (decoder #[35, 48, 85, 0])

private theorem decode61 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 61 := by
  have native : chunks[61]! = #[35, 52, 101, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00653423#32) in m under profile as callerInstruction
    agrees (decoder #[35, 52, 101, 0])

private theorem decode62 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 62 := by
  have native : chunks[62]! = #[35, 56, 117, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00753823#32) in m under profile as callerInstruction
    agrees (decoder #[35, 56, 117, 0])

private theorem decode63 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 63 := by
  have native : chunks[63]! = #[35, 60, 197, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01c53c23#32) in m under profile as callerInstruction
    agrees (decoder #[35, 60, 197, 1])

private theorem decode64 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 64 := by
  have native : chunks[64]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decoder #[130, 128])

def Add03Indexes : List Nat := [60, 61, 62, 63, 64]

theorem Add03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Add03Indexes) : Certificate m i := by
  simp only [Add03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode60 m profile
  · exact decode61 m profile
  · exact decode62 m profile
  · exact decode63 m profile
  · exact decode64 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
