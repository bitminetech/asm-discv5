import Proofs.AES128GCMAD.RISCVWrapper
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem openDecode40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 40 := by
  reseed_sail_decode32 (0x202b823#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 40)

private theorem openDecode41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 41 := by
  reseed_sail_decode32 (0x202bc23#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 41)

private theorem openDecode42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 42 := by
  reseed_sail_decode32 (0x93303#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 42)

private theorem openDecode43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 43 := by
  reseed_sail_decode32 (0x896383#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 43)

private theorem openDecode44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 44 := by
  reseed_sail_decode32 (0x62b823#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 44)

private theorem openDecode45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 45 := by
  reseed_sail_decode32 (0x72ac23#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 45)

private theorem openDecode46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 46 := by
  reseed_sail_decode32 (0x1000e37#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 46)

private theorem openDecode47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 47 := by
  reseed_sail_decode32 (0x1c2ae23#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 47)

private theorem openDecode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 48 := by
  reseed_sail_decode32 (0x32010e93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 48)

private theorem openDecode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 49 := by
  reseed_sail_decode32 (0x6eb023#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 49)

private theorem openDecode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 50 := by
  reseed_sail_decode32 (0x7ea423#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 50)

private theorem openDecode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 51 := by
  reseed_sail_decode32 (0x2000e37#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 51)

private theorem openDecode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 52 := by
  reseed_sail_decode32 (0x1cea623#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 52)

private theorem openDecode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 53 := by
  reseed_sail_decode32 (0x30010e93#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 53)

private theorem openDecode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 54 := by
  reseed_sail_decode32 (0xeb023#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 54)

private theorem openDecode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 55 := by
  reseed_sail_decode32 (0xeb423#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 55)

private theorem openDecode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 56 := by
  reseed_sail_decode16 (0x850a#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 56)

private theorem openDecode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 57 := by
  reseed_sail_decode16 (0x58c#16) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 57)

private theorem openDecode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 58 := by
  reseed_sail_decode32 (0x4f2000ef#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 58)

private theorem openDecode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m 59 := by
  reseed_sail_decode32 (0x89bb83#32) in m under profile as aesInstruction
    agrees ((fun j => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions[j]!) 59)

def openUserIndexes2 : List Nat := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]

theorem openUserDecodePart2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ openUserIndexes2) : ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m i := by
  simp only [openUserIndexes2, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact openDecode40 m profile
  · exact openDecode41 m profile
  · exact openDecode42 m profile
  · exact openDecode43 m profile
  · exact openDecode44 m profile
  · exact openDecode45 m profile
  · exact openDecode46 m profile
  · exact openDecode47 m profile
  · exact openDecode48 m profile
  · exact openDecode49 m profile
  · exact openDecode50 m profile
  · exact openDecode51 m profile
  · exact openDecode52 m profile
  · exact openDecode53 m profile
  · exact openDecode54 m profile
  · exact openDecode55 m profile
  · exact openDecode56 m profile
  · exact openDecode57 m profile
  · exact openDecode58 m profile
  · exact openDecode59 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
