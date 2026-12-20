import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 480 (0x5c14f83#32)
user_sign32 481 (0x1f8e8b3#32)
user_sign16 482 (0x8a2#16)
user_sign32 483 (0x5d14f83#32)
user_sign32 484 (0x1f8e8b3#32)
user_sign16 485 (0x8a2#16)
user_sign32 486 (0x5e14f83#32)
user_sign32 487 (0x1f8e8b3#32)
user_sign16 488 (0x8a2#16)
user_sign32 489 (0x5f14f83#32)
user_sign32 490 (0x1f8e8b3#32)
user_sign32 491 (0x6014803#32)
user_sign16 492 (0x822#16)
user_sign32 493 (0x6114f83#32)
user_sign32 494 (0x1f86833#32)
user_sign16 495 (0x822#16)
user_sign32 496 (0x6214f83#32)
user_sign32 497 (0x1f86833#32)
user_sign16 498 (0x822#16)
user_sign32 499 (0x6314f83#32)
user_sign32 500 (0x1f86833#32)
user_sign16 501 (0x822#16)
user_sign32 502 (0x6414f83#32)
user_sign32 503 (0x1f86833#32)

def sites20 : List Nat := [480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503]

theorem part20 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites20) : Certificate m i := by
  simp only [sites20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site480 m profile
  · exact site481 m profile
  · exact site482 m profile
  · exact site483 m profile
  · exact site484 m profile
  · exact site485 m profile
  · exact site486 m profile
  · exact site487 m profile
  · exact site488 m profile
  · exact site489 m profile
  · exact site490 m profile
  · exact site491 m profile
  · exact site492 m profile
  · exact site493 m profile
  · exact site494 m profile
  · exact site495 m profile
  · exact site496 m profile
  · exact site497 m profile
  · exact site498 m profile
  · exact site499 m profile
  · exact site500 m profile
  · exact site501 m profile
  · exact site502 m profile
  · exact site503 m profile

end Discv5.IDSign.RISCV64.Linux
