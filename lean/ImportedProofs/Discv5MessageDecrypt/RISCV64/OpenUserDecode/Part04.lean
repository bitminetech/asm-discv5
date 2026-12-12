import Proofs.AES128GCMAD.RISCVWrapper
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem openDecode80 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 80 := by
  reseed_sail_decode32 (0x302df93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 80)

private theorem openDecode81 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 81 := by
  reseed_sail_decode32 (0x1f380a3#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 81)

private theorem openDecode82 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 82 := by
  reseed_sail_decode32 (0x282df93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 82)

private theorem openDecode83 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 83 := by
  reseed_sail_decode32 (0x1f38123#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 83)

private theorem openDecode84 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 84 := by
  reseed_sail_decode32 (0x202df93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 84)

private theorem openDecode85 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 85 := by
  reseed_sail_decode32 (0x1f381a3#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 85)

private theorem openDecode86 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 86 := by
  reseed_sail_decode32 (0x182df93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 86)

private theorem openDecode87 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 87 := by
  reseed_sail_decode32 (0x1f38223#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 87)

private theorem openDecode88 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 88 := by
  reseed_sail_decode32 (0x102df93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 88)

private theorem openDecode89 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 89 := by
  reseed_sail_decode32 (0x1f382a3#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 89)

private theorem openDecode90 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 90 := by
  reseed_sail_decode32 (0x82df93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 90)

private theorem openDecode91 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 91 := by
  reseed_sail_decode32 (0x1f38323#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 91)

private theorem openDecode92 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 92 := by
  reseed_sail_decode32 (0x2df93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 92)

private theorem openDecode93 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 93 := by
  reseed_sail_decode32 (0x1f383a3#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 93)

private theorem openDecode94 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 94 := by
  reseed_sail_decode32 (0x3835f93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 94)

private theorem openDecode95 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 95 := by
  reseed_sail_decode32 (0x1f38423#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 95)

private theorem openDecode96 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 96 := by
  reseed_sail_decode32 (0x3035f93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 96)

private theorem openDecode97 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 97 := by
  reseed_sail_decode32 (0x1f384a3#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 97)

private theorem openDecode98 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 98 := by
  reseed_sail_decode32 (0x2835f93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 98)

private theorem openDecode99 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 99 := by
  reseed_sail_decode32 (0x1f38523#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 99)

def openUserIndexes4 : List Nat := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]

theorem openUserDecodePart4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ openUserIndexes4) : ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m i := by
  simp only [openUserIndexes4, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact openDecode80 m profile
  · exact openDecode81 m profile
  · exact openDecode82 m profile
  · exact openDecode83 m profile
  · exact openDecode84 m profile
  · exact openDecode85 m profile
  · exact openDecode86 m profile
  · exact openDecode87 m profile
  · exact openDecode88 m profile
  · exact openDecode89 m profile
  · exact openDecode90 m profile
  · exact openDecode91 m profile
  · exact openDecode92 m profile
  · exact openDecode93 m profile
  · exact openDecode94 m profile
  · exact openDecode95 m profile
  · exact openDecode96 m profile
  · exact openDecode97 m profile
  · exact openDecode98 m profile
  · exact openDecode99 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
