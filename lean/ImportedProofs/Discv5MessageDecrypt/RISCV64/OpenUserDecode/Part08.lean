import Proofs.AES128GCMAD.RISCVWrapper
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem openDecode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 160 := by
  reseed_sail_decode32 (0xa3cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 160)

private theorem openDecode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 161 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 161)

private theorem openDecode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 162 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 162)

private theorem openDecode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 163 := by
  reseed_sail_decode32 (0x93cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 163)

private theorem openDecode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 164 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 164)

private theorem openDecode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 165 := by
  reseed_sail_decode16 (0xe22#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 165)

private theorem openDecode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 166 := by
  reseed_sail_decode32 (0x83cf83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 166)

private theorem openDecode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 167 := by
  reseed_sail_decode32 (0x1fe6e33#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 167)

private theorem openDecode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 168 := by
  reseed_sail_decode32 (0x1c34333#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 168)

private theorem openDecode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 169 := by
  reseed_sail_decode32 (0x62e2b3#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 169)

private theorem openDecode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 170 := by
  reseed_sail_decode16 (0x450d#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 170)

private theorem openDecode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 171 := by
  reseed_sail_decode32 (0x2029163#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 171)

private theorem openDecode172 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 172 := by
  reseed_sail_decode16 (0x850a#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 172)

private theorem openDecode173 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 173 := by
  reseed_sail_decode16 (0x160c#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 173)

private theorem openDecode174 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 174 := by
  reseed_sail_decode16 (0x865e#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 174)

private theorem openDecode175 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 175 := by
  reseed_sail_decode32 (0x18a8693#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 175)

private theorem openDecode176 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 176 := by
  reseed_sail_decode16 (0x875a#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 176)

private theorem openDecode177 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 177 := by
  reseed_sail_decode16 (0x4785#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 177)

private theorem openDecode178 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 178 := by
  reseed_sail_decode32 (0x168000ef#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 178)

private theorem openDecode179 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 179 := by
  reseed_sail_decode16 (0x42e1#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 179)

def openUserIndexes8 : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]

theorem openUserDecodePart8 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ openUserIndexes8) : ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m i := by
  simp only [openUserIndexes8, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact openDecode160 m profile
  · exact openDecode161 m profile
  · exact openDecode162 m profile
  · exact openDecode163 m profile
  · exact openDecode164 m profile
  · exact openDecode165 m profile
  · exact openDecode166 m profile
  · exact openDecode167 m profile
  · exact openDecode168 m profile
  · exact openDecode169 m profile
  · exact openDecode170 m profile
  · exact openDecode171 m profile
  · exact openDecode172 m profile
  · exact openDecode173 m profile
  · exact openDecode174 m profile
  · exact openDecode175 m profile
  · exact openDecode176 m profile
  · exact openDecode177 m profile
  · exact openDecode178 m profile
  · exact openDecode179 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
