import Proofs.AES128GHASH.RISCV64.Linked
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem hashDecode100 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 100 := by
  reseed_sail_decode32 (0x34383#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 100)

private theorem hashDecode101 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 101 := by
  reseed_sail_decode32 (0x510333#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 101)

private theorem hashDecode102 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 102 := by
  reseed_sail_decode32 (0x730023#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 102)

private theorem hashDecode103 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 103 := by
  reseed_sail_decode16 (0x285#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 103)

private theorem hashDecode104 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 104 := by
  reseed_sail_decode32 (0xfed2e7e3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 104)

private theorem hashDecode105 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 105 := by
  reseed_sail_decode16 (0x860a#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 105)

private theorem hashDecode106 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 106 := by
  reseed_sail_decode16 (0x46c1#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 106)

private theorem hashDecode107 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 107 := by
  reseed_sail_decode32 (0x64283#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 107)

private theorem hashDecode108 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 108 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 108)

private theorem hashDecode109 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 109 := by
  reseed_sail_decode32 (0x164f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 109)

private theorem hashDecode110 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 110 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 110)

private theorem hashDecode111 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 111 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 111)

private theorem hashDecode112 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 112 := by
  reseed_sail_decode32 (0x264f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 112)

private theorem hashDecode113 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 113 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 113)

private theorem hashDecode114 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 114 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 114)

private theorem hashDecode115 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 115 := by
  reseed_sail_decode32 (0x364f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 115)

private theorem hashDecode116 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 116 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 116)

private theorem hashDecode117 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 117 := by
  reseed_sail_decode16 (0x2a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 117)

private theorem hashDecode118 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 118 := by
  reseed_sail_decode32 (0x464f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 118)

private theorem hashDecode119 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 119 := by
  reseed_sail_decode32 (0x1f2e2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 119)

def hashUserIndexes5 : List Nat := [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119]

theorem hashUserDecodePart5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ hashUserIndexes5) : ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m i := by
  simp only [hashUserIndexes5, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact hashDecode100 m profile
  · exact hashDecode101 m profile
  · exact hashDecode102 m profile
  · exact hashDecode103 m profile
  · exact hashDecode104 m profile
  · exact hashDecode105 m profile
  · exact hashDecode106 m profile
  · exact hashDecode107 m profile
  · exact hashDecode108 m profile
  · exact hashDecode109 m profile
  · exact hashDecode110 m profile
  · exact hashDecode111 m profile
  · exact hashDecode112 m profile
  · exact hashDecode113 m profile
  · exact hashDecode114 m profile
  · exact hashDecode115 m profile
  · exact hashDecode116 m profile
  · exact hashDecode117 m profile
  · exact hashDecode118 m profile
  · exact hashDecode119 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
