import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 504 (0x822#16)
user_sign32 505 (0x6514f83#32)
user_sign32 506 (0x1f86833#32)
user_sign16 507 (0x822#16)
user_sign32 508 (0x6614f83#32)
user_sign32 509 (0x1f86833#32)
user_sign16 510 (0x822#16)
user_sign32 511 (0x6714f83#32)
user_sign32 512 (0x1f86833#32)
user_sign32 513 (0x6814783#32)
user_sign16 514 (0x7a2#16)
user_sign32 515 (0x6914f83#32)
user_sign32 516 (0x1f7e7b3#32)
user_sign16 517 (0x7a2#16)
user_sign32 518 (0x6a14f83#32)
user_sign32 519 (0x1f7e7b3#32)
user_sign16 520 (0x7a2#16)
user_sign32 521 (0x6b14f83#32)
user_sign32 522 (0x1f7e7b3#32)
user_sign16 523 (0x7a2#16)
user_sign32 524 (0x6c14f83#32)
user_sign32 525 (0x1f7e7b3#32)
user_sign16 526 (0x7a2#16)
user_sign32 527 (0x6d14f83#32)

def sites21 : List Nat := [504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527]

theorem part21 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites21) : Certificate m i := by
  simp only [sites21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site504 m profile
  · exact site505 m profile
  · exact site506 m profile
  · exact site507 m profile
  · exact site508 m profile
  · exact site509 m profile
  · exact site510 m profile
  · exact site511 m profile
  · exact site512 m profile
  · exact site513 m profile
  · exact site514 m profile
  · exact site515 m profile
  · exact site516 m profile
  · exact site517 m profile
  · exact site518 m profile
  · exact site519 m profile
  · exact site520 m profile
  · exact site521 m profile
  · exact site522 m profile
  · exact site523 m profile
  · exact site524 m profile
  · exact site525 m profile
  · exact site526 m profile
  · exact site527 m profile

end Discv5.IDSign.RISCV64.Linux
