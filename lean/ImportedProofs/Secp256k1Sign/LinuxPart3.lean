import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 72 (0x1f7e7b3#32)
user_sign16 73 (0x7a2#16)
user_sign32 74 (0x144cf83#32)
user_sign32 75 (0x1f7e7b3#32)
user_sign16 76 (0x7a2#16)
user_sign32 77 (0x154cf83#32)
user_sign32 78 (0x1f7e7b3#32)
user_sign16 79 (0x7a2#16)
user_sign32 80 (0x164cf83#32)
user_sign32 81 (0x1f7e7b3#32)
user_sign16 82 (0x7a2#16)
user_sign32 83 (0x174cf83#32)
user_sign32 84 (0x1f7e7b3#32)
user_sign32 85 (0x184c703#32)
user_sign16 86 (0x722#16)
user_sign32 87 (0x194cf83#32)
user_sign32 88 (0x1f76733#32)
user_sign16 89 (0x722#16)
user_sign32 90 (0x1a4cf83#32)
user_sign32 91 (0x1f76733#32)
user_sign16 92 (0x722#16)
user_sign32 93 (0x1b4cf83#32)
user_sign32 94 (0x1f76733#32)
user_sign16 95 (0x722#16)

def sites3 : List Nat := [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

theorem part3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites3) : Certificate m i := by
  simp only [sites3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site72 m profile
  · exact site73 m profile
  · exact site74 m profile
  · exact site75 m profile
  · exact site76 m profile
  · exact site77 m profile
  · exact site78 m profile
  · exact site79 m profile
  · exact site80 m profile
  · exact site81 m profile
  · exact site82 m profile
  · exact site83 m profile
  · exact site84 m profile
  · exact site85 m profile
  · exact site86 m profile
  · exact site87 m profile
  · exact site88 m profile
  · exact site89 m profile
  · exact site90 m profile
  · exact site91 m profile
  · exact site92 m profile
  · exact site93 m profile
  · exact site94 m profile
  · exact site95 m profile

end Discv5.IDSign.RISCV64.Linux
