import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part00
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part01
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part02
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part03
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part04
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part05
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part06
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part07
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part08
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part09
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode.Part10

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private def hashUserIndexGroups : List (List Nat) := [hashUserIndexes0, hashUserIndexes1, hashUserIndexes2, hashUserIndexes3, hashUserIndexes4, hashUserIndexes5, hashUserIndexes6, hashUserIndexes7, hashUserIndexes8, hashUserIndexes9, hashUserIndexes10]

private theorem hashUserCoverage :
    List.range AES128GHASH.RV64.imageBytes.length = hashUserIndexGroups.flatten := by decide +kernel

theorem hashUserDecoder (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (inside : i < AES128GHASH.RV64.imageBytes.length) : ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m i := by
  have member := List.mem_range.mpr inside
  rw [hashUserCoverage] at member
  obtain ⟨group, source, found⟩ := List.mem_flatten.mp member
  simp only [hashUserIndexGroups, List.mem_cons, List.not_mem_nil, or_false] at source
  rcases source with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hashUserDecodePart0 m profile i found
  · exact hashUserDecodePart1 m profile i found
  · exact hashUserDecodePart2 m profile i found
  · exact hashUserDecodePart3 m profile i found
  · exact hashUserDecodePart4 m profile i found
  · exact hashUserDecodePart5 m profile i found
  · exact hashUserDecodePart6 m profile i found
  · exact hashUserDecodePart7 m profile i found
  · exact hashUserDecodePart8 m profile i found
  · exact hashUserDecodePart9 m profile i found
  · exact hashUserDecodePart10 m profile i found

#print axioms hashUserDecoder
end Discv5.MessageDecrypt.RISCV64
