import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part00
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part01
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part02
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part03
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part04
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part05
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part06
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part07
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part08
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode.Part09

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private def openUserIndexGroups : List (List Nat) := [openUserIndexes0, openUserIndexes1, openUserIndexes2, openUserIndexes3, openUserIndexes4, openUserIndexes5, openUserIndexes6, openUserIndexes7, openUserIndexes8, openUserIndexes9]

private theorem openUserCoverage :
    List.range Crypto.AES128GCMAD.RISCV64.instructions.length = openUserIndexGroups.flatten := by decide +kernel

theorem openUserDecoder (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (inside : i < Crypto.AES128GCMAD.RISCV64.instructions.length) : ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions m i := by
  have member := List.mem_range.mpr inside
  rw [openUserCoverage] at member
  obtain ⟨group, source, found⟩ := List.mem_flatten.mp member
  simp only [openUserIndexGroups, List.mem_cons, List.not_mem_nil, or_false] at source
  rcases source with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact openUserDecodePart0 m profile i found
  · exact openUserDecodePart1 m profile i found
  · exact openUserDecodePart2 m profile i found
  · exact openUserDecodePart3 m profile i found
  · exact openUserDecodePart4 m profile i found
  · exact openUserDecodePart5 m profile i found
  · exact openUserDecodePart6 m profile i found
  · exact openUserDecodePart7 m profile i found
  · exact openUserDecodePart8 m profile i found
  · exact openUserDecodePart9 m profile i found

#print axioms openUserDecoder
end Discv5.MessageDecrypt.RISCV64
