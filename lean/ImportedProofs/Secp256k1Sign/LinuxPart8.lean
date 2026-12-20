import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 192 (0x7a2#16)
user_sign32 193 (0x1594f83#32)
user_sign32 194 (0x1f7e7b3#32)
user_sign16 195 (0x7a2#16)
user_sign32 196 (0x1694f83#32)
user_sign32 197 (0x1f7e7b3#32)
user_sign16 198 (0x7a2#16)
user_sign32 199 (0x1794f83#32)
user_sign32 200 (0x1f7e7b3#32)
user_sign32 201 (0x1894703#32)
user_sign16 202 (0x722#16)
user_sign32 203 (0x1994f83#32)
user_sign32 204 (0x1f76733#32)
user_sign16 205 (0x722#16)
user_sign32 206 (0x1a94f83#32)
user_sign32 207 (0x1f76733#32)
user_sign16 208 (0x722#16)
user_sign32 209 (0x1b94f83#32)
user_sign32 210 (0x1f76733#32)
user_sign16 211 (0x722#16)
user_sign32 212 (0x1c94f83#32)
user_sign32 213 (0x1f76733#32)
user_sign16 214 (0x722#16)
user_sign32 215 (0x1d94f83#32)

def sites8 : List Nat := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215]

theorem part8 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites8) : Certificate m i := by
  simp only [sites8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site192 m profile
  · exact site193 m profile
  · exact site194 m profile
  · exact site195 m profile
  · exact site196 m profile
  · exact site197 m profile
  · exact site198 m profile
  · exact site199 m profile
  · exact site200 m profile
  · exact site201 m profile
  · exact site202 m profile
  · exact site203 m profile
  · exact site204 m profile
  · exact site205 m profile
  · exact site206 m profile
  · exact site207 m profile
  · exact site208 m profile
  · exact site209 m profile
  · exact site210 m profile
  · exact site211 m profile
  · exact site212 m profile
  · exact site213 m profile
  · exact site214 m profile
  · exact site215 m profile

end Discv5.IDSign.RISCV64.Linux
