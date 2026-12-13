import ImportedProofs.Secp256k1Decompress.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 160 := by
  have native : instructions[160]! = #[138, 112] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x708a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[138, 112])

private theorem decode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 161 := by
  have native : instructions[161]! = #[42, 116] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x742a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[42, 116])

private theorem decode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 162 := by
  have native : instructions[162]! = #[202, 116] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x74ca#16) in m under profile as callerInstruction
    agrees (decodeChunk #[202, 116])

private theorem decode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 163 := by
  have native : instructions[163]! = #[106, 121] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x796a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[106, 121])

private theorem decode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 164 := by
  have native : instructions[164]! = #[142, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x698e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[142, 105])

private theorem decode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 165 := by
  have native : instructions[165]! = #[46, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6a2e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[46, 106])

private theorem decode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 166 := by
  have native : instructions[166]! = #[206, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6ace#16) in m under profile as callerInstruction
    agrees (decodeChunk #[206, 106])

private theorem decode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 167 := by
  have native : instructions[167]! = #[110, 107] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6b6e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[110, 107])

private theorem decode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 168 := by
  have native : instructions[168]! = #[142, 123] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7b8e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[142, 123])

private theorem decode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 169 := by
  have native : instructions[169]! = #[46, 124] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7c2e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[46, 124])

private theorem decode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 170 := by
  have native : instructions[170]! = #[206, 124] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7cce#16) in m under profile as callerInstruction
    agrees (decodeChunk #[206, 124])

private theorem decode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 171 := by
  have native : instructions[171]! = #[110, 125] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7d6e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[110, 125])

private theorem decode172 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 172 := by
  have native : instructions[172]! = #[146, 109] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6d92#16) in m under profile as callerInstruction
    agrees (decodeChunk #[146, 109])

private theorem decode173 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 173 := by
  have native : instructions[173]! = #[81, 97] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6151#16) in m under profile as callerInstruction
    agrees (decodeChunk #[81, 97])

private theorem decode174 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 174 := by
  have native : instructions[174]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decodeChunk #[130, 128])

def Wrapper10Indexes : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174]

theorem Wrapper10Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper10Indexes) : Certificate m i := by
  simp only [Wrapper10Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode160 m profile
  · exact decode161 m profile
  · exact decode162 m profile
  · exact decode163 m profile
  · exact decode164 m profile
  · exact decode165 m profile
  · exact decode166 m profile
  · exact decode167 m profile
  · exact decode168 m profile
  · exact decode169 m profile
  · exact decode170 m profile
  · exact decode171 m profile
  · exact decode172 m profile
  · exact decode173 m profile
  · exact decode174 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Decompress.RISCV64
