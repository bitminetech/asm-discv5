import Proofs.AES128GCMAD.RISCVWrapper
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem openDecode140 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 140 := by
  reseed_sail_decode32 (0x13cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 140)

private theorem openDecode141 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 141 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 141)

private theorem openDecode142 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 142 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 142)

private theorem openDecode143 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 143 := by
  reseed_sail_decode32 (0x3cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 143)

private theorem openDecode144 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 144 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 144)

private theorem openDecode145 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 145 := by
  reseed_sail_decode32 (0x1c2c2b3#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 145)

private theorem openDecode146 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 146 := by
  reseed_sail_decode32 (0xf3ce03#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 146)

private theorem openDecode147 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 147 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 147)

private theorem openDecode148 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 148 := by
  reseed_sail_decode32 (0xe3cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 148)

private theorem openDecode149 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 149 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 149)

private theorem openDecode150 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 150 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 150)

private theorem openDecode151 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 151 := by
  reseed_sail_decode32 (0xd3cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 151)

private theorem openDecode152 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 152 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 152)

private theorem openDecode153 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 153 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 153)

private theorem openDecode154 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 154 := by
  reseed_sail_decode32 (0xc3cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 154)

private theorem openDecode155 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 155 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 155)

private theorem openDecode156 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 156 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 156)

private theorem openDecode157 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 157 := by
  reseed_sail_decode32 (0xb3cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 157)

private theorem openDecode158 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 158 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 158)

private theorem openDecode159 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 159 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 159)

def openUserIndexes7 : List Nat := [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]

theorem openUserDecodePart7 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ openUserIndexes7) : ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m i := by
  simp only [openUserIndexes7, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact openDecode140 m profile
  · exact openDecode141 m profile
  · exact openDecode142 m profile
  · exact openDecode143 m profile
  · exact openDecode144 m profile
  · exact openDecode145 m profile
  · exact openDecode146 m profile
  · exact openDecode147 m profile
  · exact openDecode148 m profile
  · exact openDecode149 m profile
  · exact openDecode150 m profile
  · exact openDecode151 m profile
  · exact openDecode152 m profile
  · exact openDecode153 m profile
  · exact openDecode154 m profile
  · exact openDecode155 m profile
  · exact openDecode156 m profile
  · exact openDecode157 m profile
  · exact openDecode158 m profile
  · exact openDecode159 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
