import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 48 (0x822#16)
user_sign32 49 (0xb4cf83#32)
user_sign32 50 (0x1f86833#32)
user_sign16 51 (0x822#16)
user_sign32 52 (0xc4cf83#32)
user_sign32 53 (0x1f86833#32)
user_sign16 54 (0x822#16)
user_sign32 55 (0xd4cf83#32)
user_sign32 56 (0x1f86833#32)
user_sign16 57 (0x822#16)
user_sign32 58 (0xe4cf83#32)
user_sign32 59 (0x1f86833#32)
user_sign16 60 (0x822#16)
user_sign32 61 (0xf4cf83#32)
user_sign32 62 (0x1f86833#32)
user_sign32 63 (0x104c783#32)
user_sign16 64 (0x7a2#16)
user_sign32 65 (0x114cf83#32)
user_sign32 66 (0x1f7e7b3#32)
user_sign16 67 (0x7a2#16)
user_sign32 68 (0x124cf83#32)
user_sign32 69 (0x1f7e7b3#32)
user_sign16 70 (0x7a2#16)
user_sign32 71 (0x134cf83#32)

def sites2 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]

theorem part2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites2) : Certificate m i := by
  simp only [sites2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site48 m profile
  · exact site49 m profile
  · exact site50 m profile
  · exact site51 m profile
  · exact site52 m profile
  · exact site53 m profile
  · exact site54 m profile
  · exact site55 m profile
  · exact site56 m profile
  · exact site57 m profile
  · exact site58 m profile
  · exact site59 m profile
  · exact site60 m profile
  · exact site61 m profile
  · exact site62 m profile
  · exact site63 m profile
  · exact site64 m profile
  · exact site65 m profile
  · exact site66 m profile
  · exact site67 m profile
  · exact site68 m profile
  · exact site69 m profile
  · exact site70 m profile
  · exact site71 m profile

end Discv5.IDSign.RISCV64.Linux
