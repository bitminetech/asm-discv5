import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 264 (0x9f10d23#32)
user_sign32 265 (0x288df93#32)
user_sign32 266 (0x9f10da3#32)
user_sign32 267 (0x208df93#32)
user_sign32 268 (0x9f10e23#32)
user_sign32 269 (0x188df93#32)
user_sign32 270 (0x9f10ea3#32)
user_sign32 271 (0x108df93#32)
user_sign32 272 (0x9f10f23#32)
user_sign32 273 (0x88df93#32)
user_sign32 274 (0x9f10fa3#32)
user_sign32 275 (0x8df93#32)
user_sign32 276 (0xbf10023#32)
user_sign32 277 (0x3885f93#32)
user_sign32 278 (0xbf100a3#32)
user_sign32 279 (0x3085f93#32)
user_sign32 280 (0xbf10123#32)
user_sign32 281 (0x2885f93#32)
user_sign32 282 (0xbf101a3#32)
user_sign32 283 (0x2085f93#32)
user_sign32 284 (0xbf10223#32)
user_sign32 285 (0x1885f93#32)
user_sign32 286 (0xbf102a3#32)
user_sign32 287 (0x1085f93#32)

def sites11 : List Nat := [264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287]

theorem part11 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites11) : Certificate m i := by
  simp only [sites11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site264 m profile
  · exact site265 m profile
  · exact site266 m profile
  · exact site267 m profile
  · exact site268 m profile
  · exact site269 m profile
  · exact site270 m profile
  · exact site271 m profile
  · exact site272 m profile
  · exact site273 m profile
  · exact site274 m profile
  · exact site275 m profile
  · exact site276 m profile
  · exact site277 m profile
  · exact site278 m profile
  · exact site279 m profile
  · exact site280 m profile
  · exact site281 m profile
  · exact site282 m profile
  · exact site283 m profile
  · exact site284 m profile
  · exact site285 m profile
  · exact site286 m profile
  · exact site287 m profile

end Discv5.IDSign.RISCV64.Linux
