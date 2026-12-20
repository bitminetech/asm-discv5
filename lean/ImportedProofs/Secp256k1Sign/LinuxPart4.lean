import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 96 (0x1c4cf83#32)
user_sign32 97 (0x1f76733#32)
user_sign16 98 (0x722#16)
user_sign32 99 (0x1d4cf83#32)
user_sign32 100 (0x1f76733#32)
user_sign16 101 (0x722#16)
user_sign32 102 (0x1e4cf83#32)
user_sign32 103 (0x1f76733#32)
user_sign16 104 (0x722#16)
user_sign32 105 (0x1f4cf83#32)
user_sign32 106 (0x1f76733#32)
user_sign32 107 (0xcb303#32)
user_sign32 108 (0x6732b3#32)
user_sign32 109 (0x8cb303#32)
user_sign32 110 (0x67b3b3#32)
user_sign32 111 (0x40678e33#32)
user_sign32 112 (0x5e3e33#32)
user_sign32 113 (0x1c3e2b3#32)
user_sign32 114 (0x10cb303#32)
user_sign32 115 (0x6833b3#32)
user_sign32 116 (0x40680e33#32)
user_sign32 117 (0x5e3e33#32)
user_sign32 118 (0x1c3e2b3#32)
user_sign32 119 (0x18cb303#32)

def sites4 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119]

theorem part4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites4) : Certificate m i := by
  simp only [sites4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site96 m profile
  · exact site97 m profile
  · exact site98 m profile
  · exact site99 m profile
  · exact site100 m profile
  · exact site101 m profile
  · exact site102 m profile
  · exact site103 m profile
  · exact site104 m profile
  · exact site105 m profile
  · exact site106 m profile
  · exact site107 m profile
  · exact site108 m profile
  · exact site109 m profile
  · exact site110 m profile
  · exact site111 m profile
  · exact site112 m profile
  · exact site113 m profile
  · exact site114 m profile
  · exact site115 m profile
  · exact site116 m profile
  · exact site117 m profile
  · exact site118 m profile
  · exact site119 m profile

end Discv5.IDSign.RISCV64.Linux
