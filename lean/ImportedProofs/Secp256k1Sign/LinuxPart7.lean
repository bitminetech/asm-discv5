import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 168 (0xc94f83#32)
user_sign32 169 (0x1f86833#32)
user_sign16 170 (0x822#16)
user_sign32 171 (0xd94f83#32)
user_sign32 172 (0x1f86833#32)
user_sign16 173 (0x822#16)
user_sign32 174 (0xe94f83#32)
user_sign32 175 (0x1f86833#32)
user_sign16 176 (0x822#16)
user_sign32 177 (0xf94f83#32)
user_sign32 178 (0x1f86833#32)
user_sign32 179 (0x1094783#32)
user_sign16 180 (0x7a2#16)
user_sign32 181 (0x1194f83#32)
user_sign32 182 (0x1f7e7b3#32)
user_sign16 183 (0x7a2#16)
user_sign32 184 (0x1294f83#32)
user_sign32 185 (0x1f7e7b3#32)
user_sign16 186 (0x7a2#16)
user_sign32 187 (0x1394f83#32)
user_sign32 188 (0x1f7e7b3#32)
user_sign16 189 (0x7a2#16)
user_sign32 190 (0x1494f83#32)
user_sign32 191 (0x1f7e7b3#32)

def sites7 : List Nat := [168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]

theorem part7 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites7) : Certificate m i := by
  simp only [sites7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site168 m profile
  · exact site169 m profile
  · exact site170 m profile
  · exact site171 m profile
  · exact site172 m profile
  · exact site173 m profile
  · exact site174 m profile
  · exact site175 m profile
  · exact site176 m profile
  · exact site177 m profile
  · exact site178 m profile
  · exact site179 m profile
  · exact site180 m profile
  · exact site181 m profile
  · exact site182 m profile
  · exact site183 m profile
  · exact site184 m profile
  · exact site185 m profile
  · exact site186 m profile
  · exact site187 m profile
  · exact site188 m profile
  · exact site189 m profile
  · exact site190 m profile
  · exact site191 m profile

end Discv5.IDSign.RISCV64.Linux
