import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 24 (0x24cf83#32)
user_sign32 25 (0x1f8e8b3#32)
user_sign16 26 (0x8a2#16)
user_sign32 27 (0x34cf83#32)
user_sign32 28 (0x1f8e8b3#32)
user_sign16 29 (0x8a2#16)
user_sign32 30 (0x44cf83#32)
user_sign32 31 (0x1f8e8b3#32)
user_sign16 32 (0x8a2#16)
user_sign32 33 (0x54cf83#32)
user_sign32 34 (0x1f8e8b3#32)
user_sign16 35 (0x8a2#16)
user_sign32 36 (0x64cf83#32)
user_sign32 37 (0x1f8e8b3#32)
user_sign16 38 (0x8a2#16)
user_sign32 39 (0x74cf83#32)
user_sign32 40 (0x1f8e8b3#32)
user_sign32 41 (0x84c803#32)
user_sign16 42 (0x822#16)
user_sign32 43 (0x94cf83#32)
user_sign32 44 (0x1f86833#32)
user_sign16 45 (0x822#16)
user_sign32 46 (0xa4cf83#32)
user_sign32 47 (0x1f86833#32)

def sites1 : List Nat := [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem part1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites1) : Certificate m i := by
  simp only [sites1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site24 m profile
  · exact site25 m profile
  · exact site26 m profile
  · exact site27 m profile
  · exact site28 m profile
  · exact site29 m profile
  · exact site30 m profile
  · exact site31 m profile
  · exact site32 m profile
  · exact site33 m profile
  · exact site34 m profile
  · exact site35 m profile
  · exact site36 m profile
  · exact site37 m profile
  · exact site38 m profile
  · exact site39 m profile
  · exact site40 m profile
  · exact site41 m profile
  · exact site42 m profile
  · exact site43 m profile
  · exact site44 m profile
  · exact site45 m profile
  · exact site46 m profile
  · exact site47 m profile

end Discv5.IDSign.RISCV64.Linux
