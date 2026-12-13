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

private theorem decode220 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 220 := by
  have native : chunks[220]! = #[131, 178, 13, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x040db283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 13, 4])

private theorem decode221 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 221 := by
  have native : chunks[221]! = #[35, 188, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454bc23#32) in m under profile as callerInstruction
    agrees (decoder #[35, 188, 84, 4])

private theorem decode222 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 222 := by
  have native : chunks[222]! = #[1, 69] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
    agrees (decoder #[1, 69])

private theorem decode223 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 223 := by
  have native : chunks[223]! = #[142, 96] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x608e#16) in m under profile as callerInstruction
    agrees (decoder #[142, 96])

private theorem decode224 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 224 := by
  have native : chunks[224]! = #[46, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x642e#16) in m under profile as callerInstruction
    agrees (decoder #[46, 100])

private theorem decode225 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 225 := by
  have native : chunks[225]! = #[206, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x64ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 100])

private theorem decode226 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 226 := by
  have native : chunks[226]! = #[110, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x696e#16) in m under profile as callerInstruction
    agrees (decoder #[110, 105])

private theorem decode227 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 227 := by
  have native : chunks[227]! = #[142, 121] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x798e#16) in m under profile as callerInstruction
    agrees (decoder #[142, 121])

private theorem decode228 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 228 := by
  have native : chunks[228]! = #[46, 122] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2e#16) in m under profile as callerInstruction
    agrees (decoder #[46, 122])

private theorem decode229 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 229 := by
  have native : chunks[229]! = #[206, 122] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7ace#16) in m under profile as callerInstruction
    agrees (decoder #[206, 122])

private theorem decode230 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 230 := by
  have native : chunks[230]! = #[110, 123] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7b6e#16) in m under profile as callerInstruction
    agrees (decoder #[110, 123])

private theorem decode231 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 231 := by
  have native : chunks[231]! = #[146, 107] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6b92#16) in m under profile as callerInstruction
    agrees (decoder #[146, 107])

private theorem decode232 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 232 := by
  have native : chunks[232]! = #[50, 108] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6c32#16) in m under profile as callerInstruction
    agrees (decoder #[50, 108])

private theorem decode233 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 233 := by
  have native : chunks[233]! = #[210, 108] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6cd2#16) in m under profile as callerInstruction
    agrees (decoder #[210, 108])

private theorem decode234 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 234 := by
  have native : chunks[234]! = #[114, 109] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6d72#16) in m under profile as callerInstruction
    agrees (decoder #[114, 109])

private theorem decode235 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 235 := by
  have native : chunks[235]! = #[146, 125] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7d92#16) in m under profile as callerInstruction
    agrees (decoder #[146, 125])

private theorem decode236 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 236 := by
  have native : chunks[236]! = #[85, 97] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6155#16) in m under profile as callerInstruction
    agrees (decoder #[85, 97])

private theorem decode237 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 237 := by
  have native : chunks[237]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decoder #[130, 128])

def Lift11Indexes : List Nat := [220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237]

theorem Lift11Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift11Indexes) : Certificate m i := by
  simp only [Lift11Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode220 m profile
  · exact decode221 m profile
  · exact decode222 m profile
  · exact decode223 m profile
  · exact decode224 m profile
  · exact decode225 m profile
  · exact decode226 m profile
  · exact decode227 m profile
  · exact decode228 m profile
  · exact decode229 m profile
  · exact decode230 m profile
  · exact decode231 m profile
  · exact decode232 m profile
  · exact decode233 m profile
  · exact decode234 m profile
  · exact decode235 m profile
  · exact decode236 m profile
  · exact decode237 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
