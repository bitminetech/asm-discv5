import Proofs.AES128GHASH.RISCV64.Linked
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem hashDecode20 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 20 := by
  reseed_sail_decode32 (0x654f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 20)

private theorem hashDecode21 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 21 := by
  reseed_sail_decode32 (0x1f76733#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 21)

private theorem hashDecode22 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 22 := by
  reseed_sail_decode16 (0x722#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 22)

private theorem hashDecode23 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 23 := by
  reseed_sail_decode32 (0x754f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 23)

private theorem hashDecode24 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 24 := by
  reseed_sail_decode32 (0x1f76733#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 24)

private theorem hashDecode25 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 25 := by
  reseed_sail_decode32 (0x854783#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 25)

private theorem hashDecode26 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 26 := by
  reseed_sail_decode16 (0x7a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 26)

private theorem hashDecode27 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 27 := by
  reseed_sail_decode32 (0x954f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 27)

private theorem hashDecode28 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 28 := by
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 28)

private theorem hashDecode29 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 29 := by
  reseed_sail_decode16 (0x7a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 29)

private theorem hashDecode30 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 30 := by
  reseed_sail_decode32 (0xa54f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 30)

private theorem hashDecode31 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 31 := by
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 31)

private theorem hashDecode32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 32 := by
  reseed_sail_decode16 (0x7a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 32)

private theorem hashDecode33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 33 := by
  reseed_sail_decode32 (0xb54f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 33)

private theorem hashDecode34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 34 := by
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 34)

private theorem hashDecode35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 35 := by
  reseed_sail_decode16 (0x7a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 35)

private theorem hashDecode36 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 36 := by
  reseed_sail_decode32 (0xc54f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 36)

private theorem hashDecode37 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 37 := by
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 37)

private theorem hashDecode38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 38 := by
  reseed_sail_decode16 (0x7a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 38)

private theorem hashDecode39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 39 := by
  reseed_sail_decode32 (0xd54f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 39)

def hashUserIndexes1 : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

theorem hashUserDecodePart1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ hashUserIndexes1) : ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m i := by
  simp only [hashUserIndexes1, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact hashDecode20 m profile
  · exact hashDecode21 m profile
  · exact hashDecode22 m profile
  · exact hashDecode23 m profile
  · exact hashDecode24 m profile
  · exact hashDecode25 m profile
  · exact hashDecode26 m profile
  · exact hashDecode27 m profile
  · exact hashDecode28 m profile
  · exact hashDecode29 m profile
  · exact hashDecode30 m profile
  · exact hashDecode31 m profile
  · exact hashDecode32 m profile
  · exact hashDecode33 m profile
  · exact hashDecode34 m profile
  · exact hashDecode35 m profile
  · exact hashDecode36 m profile
  · exact hashDecode37 m profile
  · exact hashDecode38 m profile
  · exact hashDecode39 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
