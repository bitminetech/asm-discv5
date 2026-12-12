import Proofs.AES128GHASH.RISCV64.Linked
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem hashDecode120 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 120 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 120)

private theorem hashDecode121 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 121 := by
  reseed_sail_decode32 (0x564f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 121)

private theorem hashDecode122 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 122 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 122)

private theorem hashDecode123 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 123 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 123)

private theorem hashDecode124 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 124 := by
  reseed_sail_decode32 (0x664f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 124)

private theorem hashDecode125 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 125 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 125)

private theorem hashDecode126 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 126 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 126)

private theorem hashDecode127 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 127 := by
  reseed_sail_decode32 (0x764f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 127)

private theorem hashDecode128 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 128 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 128)

private theorem hashDecode129 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 129 := by
  reseed_sail_decode32 (0x574733#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 129)

private theorem hashDecode130 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 130 := by
  reseed_sail_decode32 (0x864283#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 130)

private theorem hashDecode131 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 131 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 131)

private theorem hashDecode132 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 132 := by
  reseed_sail_decode32 (0x964f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 132)

private theorem hashDecode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 133 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 133)

private theorem hashDecode134 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 134 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 134)

private theorem hashDecode135 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 135 := by
  reseed_sail_decode32 (0xa64f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 135)

private theorem hashDecode136 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 136 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 136)

private theorem hashDecode137 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 137 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 137)

private theorem hashDecode138 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 138 := by
  reseed_sail_decode32 (0xb64f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 138)

private theorem hashDecode139 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 139 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 139)

def hashUserIndexes6 : List Nat := [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]

theorem hashUserDecodePart6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ hashUserIndexes6) : ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m i := by
  simp only [hashUserIndexes6, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact hashDecode120 m profile
  · exact hashDecode121 m profile
  · exact hashDecode122 m profile
  · exact hashDecode123 m profile
  · exact hashDecode124 m profile
  · exact hashDecode125 m profile
  · exact hashDecode126 m profile
  · exact hashDecode127 m profile
  · exact hashDecode128 m profile
  · exact hashDecode129 m profile
  · exact hashDecode130 m profile
  · exact hashDecode131 m profile
  · exact hashDecode132 m profile
  · exact hashDecode133 m profile
  · exact hashDecode134 m profile
  · exact hashDecode135 m profile
  · exact hashDecode136 m profile
  · exact hashDecode137 m profile
  · exact hashDecode138 m profile
  · exact hashDecode139 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
