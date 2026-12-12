import Proofs.AES128GHASH.RISCV64.Linked
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem hashDecode40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 40 := by
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 40)

private theorem hashDecode41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 41 := by
  reseed_sail_decode16 (0x7a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 41)

private theorem hashDecode42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 42 := by
  reseed_sail_decode32 (0xe54f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 42)

private theorem hashDecode43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 43 := by
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 43)

private theorem hashDecode44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 44 := by
  reseed_sail_decode16 (0x7a2#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 44)

private theorem hashDecode45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 45 := by
  reseed_sail_decode32 (0xf54f83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 45)

private theorem hashDecode46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 46 := by
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 46)

private theorem hashDecode47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 47 := by
  reseed_sail_decode32 (0x5c803#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 47)

private theorem hashDecode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 48 := by
  reseed_sail_decode16 (0x822#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 48)

private theorem hashDecode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 49 := by
  reseed_sail_decode32 (0x15cf83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 49)

private theorem hashDecode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 50 := by
  reseed_sail_decode32 (0x1f86833#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 50)

private theorem hashDecode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 51 := by
  reseed_sail_decode16 (0x822#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 51)

private theorem hashDecode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 52 := by
  reseed_sail_decode32 (0x25cf83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 52)

private theorem hashDecode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 53 := by
  reseed_sail_decode32 (0x1f86833#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 53)

private theorem hashDecode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 54 := by
  reseed_sail_decode16 (0x822#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 54)

private theorem hashDecode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 55 := by
  reseed_sail_decode32 (0x35cf83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 55)

private theorem hashDecode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 56 := by
  reseed_sail_decode32 (0x1f86833#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 56)

private theorem hashDecode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 57 := by
  reseed_sail_decode16 (0x822#16) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 57)

private theorem hashDecode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 58 := by
  reseed_sail_decode32 (0x45cf83#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 58)

private theorem hashDecode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m 59 := by
  reseed_sail_decode32 (0x1f86833#32) in m under profile as ghashUserProject
    agrees ((fun j => AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes[j]!) 59)

def hashUserIndexes2 : List Nat := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]

theorem hashUserDecodePart2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ hashUserIndexes2) : ChunkImageDecodeAt ghashUserProject AES128GHASH.RV64.decodeGhash AES128GHASH.RV64.imageBytes m i := by
  simp only [hashUserIndexes2, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact hashDecode40 m profile
  · exact hashDecode41 m profile
  · exact hashDecode42 m profile
  · exact hashDecode43 m profile
  · exact hashDecode44 m profile
  · exact hashDecode45 m profile
  · exact hashDecode46 m profile
  · exact hashDecode47 m profile
  · exact hashDecode48 m profile
  · exact hashDecode49 m profile
  · exact hashDecode50 m profile
  · exact hashDecode51 m profile
  · exact hashDecode52 m profile
  · exact hashDecode53 m profile
  · exact hashDecode54 m profile
  · exact hashDecode55 m profile
  · exact hashDecode56 m profile
  · exact hashDecode57 m profile
  · exact hashDecode58 m profile
  · exact hashDecode59 m profile
  · exact False.elim ‹False›
end Discv5.MessageDecrypt.RISCV64
