import Proofs.AES128GCMAD.RISCVWrapper
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem openDecode0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 0 := by
  reseed_sail_decode32 (0xc6010113#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 0)

private theorem openDecode1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 1 := by
  reseed_sail_decode32 (0x32113823#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 1)

private theorem openDecode2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 2 := by
  reseed_sail_decode32 (0x32813c23#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 2)

private theorem openDecode3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 3 := by
  reseed_sail_decode32 (0x34913023#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 3)

private theorem openDecode4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 4 := by
  reseed_sail_decode32 (0x35213423#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 4)

private theorem openDecode5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 5 := by
  reseed_sail_decode32 (0x35313823#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 5)

private theorem openDecode6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 6 := by
  reseed_sail_decode32 (0x35413c23#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 6)

private theorem openDecode7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 7 := by
  reseed_sail_decode32 (0x37513023#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 7)

private theorem openDecode8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 8 := by
  reseed_sail_decode32 (0x37613423#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 8)

private theorem openDecode9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 9 := by
  reseed_sail_decode32 (0x37713823#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 9)

private theorem openDecode10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 10 := by
  reseed_sail_decode32 (0x37813c23#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 10)

private theorem openDecode11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 11 := by
  reseed_sail_decode32 (0x39913023#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 11)

private theorem openDecode12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 12 := by
  reseed_sail_decode32 (0x39a13423#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 12)

private theorem openDecode13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 13 := by
  reseed_sail_decode32 (0x39b13823#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 13)

private theorem openDecode14 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 14 := by
  reseed_sail_decode16 (0x84aa#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 14)

private theorem openDecode15 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 15 := by
  reseed_sail_decode16 (0x892e#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 15)

private theorem openDecode16 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 16 := by
  reseed_sail_decode16 (0x89b2#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 16)

private theorem openDecode17 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 17 := by
  reseed_sail_decode16 (0x8a36#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 17)

private theorem openDecode18 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 18 := by
  reseed_sail_decode16 (0x8aba#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 18)

private theorem openDecode19 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 19 := by
  reseed_sail_decode16 (0x450d#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 19)

def openUserIndexes0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

theorem openUserDecodePart0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ openUserIndexes0) : ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m i := by
  simp only [openUserIndexes0, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact openDecode0 m profile
  · exact openDecode1 m profile
  · exact openDecode2 m profile
  · exact openDecode3 m profile
  · exact openDecode4 m profile
  · exact openDecode5 m profile
  · exact openDecode6 m profile
  · exact openDecode7 m profile
  · exact openDecode8 m profile
  · exact openDecode9 m profile
  · exact openDecode10 m profile
  · exact openDecode11 m profile
  · exact openDecode12 m profile
  · exact openDecode13 m profile
  · exact openDecode14 m profile
  · exact openDecode15 m profile
  · exact openDecode16 m profile
  · exact openDecode17 m profile
  · exact openDecode18 m profile
  · exact openDecode19 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
