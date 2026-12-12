import Proofs.AES128GHASH.RISCV64.Linked
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem hashDecode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 160 := by
  reseed_sail_decode32 (0x43f75f13#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 160)

private theorem hashDecode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 161 := by
  reseed_sail_decode16 (0x706#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 161)

private theorem hashDecode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 162 := by
  reseed_sail_decode32 (0x3f7d293#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 162)

private theorem hashDecode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 163 := by
  reseed_sail_decode32 (0x576733#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 163)

private theorem hashDecode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 164 := by
  reseed_sail_decode16 (0x786#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 164)

private theorem hashDecode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 165 := by
  reseed_sail_decode32 (0x1ee72b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 165)

private theorem hashDecode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 166 := by
  reseed_sail_decode32 (0x534333#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 166)

private theorem hashDecode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 167 := by
  reseed_sail_decode32 (0x1eef2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 167)

private theorem hashDecode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 168 := by
  reseed_sail_decode32 (0x53c3b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 168)

private theorem hashDecode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 169 := by
  reseed_sail_decode32 (0x1eff13#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 169)

private theorem hashDecode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 170 := by
  reseed_sail_decode32 (0x41e00f33#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 170)

private theorem hashDecode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 171 := by
  reseed_sail_decode32 (0x3fe1293#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 171)

private theorem hashDecode172 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 172 := by
  reseed_sail_decode32 (0x1ede93#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 172)

private theorem hashDecode173 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 173 := by
  reseed_sail_decode32 (0x5eeeb3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 173)

private theorem hashDecode174 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 174 := by
  reseed_sail_decode32 (0x1e5e13#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 174)

private theorem hashDecode175 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 175 := by
  reseed_sail_decode32 (0x1e4f2b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 175)

private theorem hashDecode176 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 176 := by
  reseed_sail_decode32 (0x5e4e33#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 176)

private theorem hashDecode177 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 177 := by
  reseed_sail_decode16 (0x147d#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 177)

private theorem hashDecode178 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 178 := by
  reseed_sail_decode16 (0xfc5d#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 178)

private theorem hashDecode179 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 179 := by
  reseed_sail_decode16 (0x871a#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 179)

def hashUserIndexes8 : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]

theorem hashUserDecodePart8 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ hashUserIndexes8) : ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m i := by
  simp only [hashUserIndexes8, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact hashDecode160 m profile
  · exact hashDecode161 m profile
  · exact hashDecode162 m profile
  · exact hashDecode163 m profile
  · exact hashDecode164 m profile
  · exact hashDecode165 m profile
  · exact hashDecode166 m profile
  · exact hashDecode167 m profile
  · exact hashDecode168 m profile
  · exact hashDecode169 m profile
  · exact hashDecode170 m profile
  · exact hashDecode171 m profile
  · exact hashDecode172 m profile
  · exact hashDecode173 m profile
  · exact hashDecode174 m profile
  · exact hashDecode175 m profile
  · exact hashDecode176 m profile
  · exact hashDecode177 m profile
  · exact hashDecode178 m profile
  · exact hashDecode179 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
