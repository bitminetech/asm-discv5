import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 120 (0x68b3b3#32)
user_sign32 121 (0x40688e33#32)
user_sign32 122 (0x5e3e33#32)
user_sign32 123 (0x1c3e2b3#32)
user_sign32 124 (0xf76333#32)
user_sign32 125 (0x1036333#32)
user_sign32 126 (0x1136333#32)
user_sign32 127 (0x603333#32)
user_sign32 128 (0x62f2b3#32)
user_sign16 129 (0x4511#16)
user_sign32 130 (0x24028ae3#32)
user_sign16 131 (0xf73a#16)
user_sign16 132 (0xfb3e#16)
user_sign16 133 (0xff42#16)
user_sign16 134 (0xe3c6#16)
user_sign32 135 (0x94883#32)
user_sign16 136 (0x8a2#16)
user_sign32 137 (0x194f83#32)
user_sign32 138 (0x1f8e8b3#32)
user_sign16 139 (0x8a2#16)
user_sign32 140 (0x294f83#32)
user_sign32 141 (0x1f8e8b3#32)
user_sign16 142 (0x8a2#16)
user_sign32 143 (0x394f83#32)

def sites5 : List Nat := [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]

theorem part5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites5) : Certificate m i := by
  simp only [sites5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site120 m profile
  · exact site121 m profile
  · exact site122 m profile
  · exact site123 m profile
  · exact site124 m profile
  · exact site125 m profile
  · exact site126 m profile
  · exact site127 m profile
  · exact site128 m profile
  · exact site129 m profile
  · exact site130 m profile
  · exact site131 m profile
  · exact site132 m profile
  · exact site133 m profile
  · exact site134 m profile
  · exact site135 m profile
  · exact site136 m profile
  · exact site137 m profile
  · exact site138 m profile
  · exact site139 m profile
  · exact site140 m profile
  · exact site141 m profile
  · exact site142 m profile
  · exact site143 m profile

end Discv5.IDSign.RISCV64.Linux
