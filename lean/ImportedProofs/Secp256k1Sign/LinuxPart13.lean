import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 312 (0xbf10923#32)
user_sign32 313 (0x2875f93#32)
user_sign32 314 (0xbf109a3#32)
user_sign32 315 (0x2075f93#32)
user_sign32 316 (0xbf10a23#32)
user_sign32 317 (0x1875f93#32)
user_sign32 318 (0xbf10aa3#32)
user_sign32 319 (0x1075f93#32)
user_sign32 320 (0xbf10b23#32)
user_sign32 321 (0x875f93#32)
user_sign32 322 (0xbf10ba3#32)
user_sign32 323 (0x75f93#32)
user_sign32 324 (0xbf10c23#32)
user_sign16 325 (0x4301#16)
user_sign32 326 (0x6483b3#32)
user_sign32 327 (0x3ce03#32)
user_sign32 328 (0x6103b3#32)
user_sign32 329 (0x7c38ca3#32)
user_sign16 330 (0x305#16)
user_sign32 331 (0x2000e93#32)
user_sign32 332 (0xffd365e3#32)
user_sign16 333 (0x4285#16)
user_sign32 334 (0x3a513423#32)
user_sign32 335 (0x3a013823#32)

def sites13 : List Nat := [312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335]

theorem part13 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites13) : Certificate m i := by
  simp only [sites13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site312 m profile
  · exact site313 m profile
  · exact site314 m profile
  · exact site315 m profile
  · exact site316 m profile
  · exact site317 m profile
  · exact site318 m profile
  · exact site319 m profile
  · exact site320 m profile
  · exact site321 m profile
  · exact site322 m profile
  · exact site323 m profile
  · exact site324 m profile
  · exact site325 m profile
  · exact site326 m profile
  · exact site327 m profile
  · exact site328 m profile
  · exact site329 m profile
  · exact site330 m profile
  · exact site331 m profile
  · exact site332 m profile
  · exact site333 m profile
  · exact site334 m profile
  · exact site335 m profile

end Discv5.IDSign.RISCV64.Linux
