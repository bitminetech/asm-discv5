import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 552 (0x7614f83#32)
user_sign32 553 (0x1f76733#32)
user_sign16 554 (0x722#16)
user_sign32 555 (0x7714f83#32)
user_sign32 556 (0x1f76733#32)
user_sign32 557 (0xcb303#32)
user_sign32 558 (0x6732b3#32)
user_sign32 559 (0x8cb303#32)
user_sign32 560 (0x67b3b3#32)
user_sign32 561 (0x40678e33#32)
user_sign32 562 (0x5e3e33#32)
user_sign32 563 (0x1c3e2b3#32)
user_sign32 564 (0x10cb303#32)
user_sign32 565 (0x6833b3#32)
user_sign32 566 (0x40680e33#32)
user_sign32 567 (0x5e3e33#32)
user_sign32 568 (0x1c3e2b3#32)
user_sign32 569 (0x18cb303#32)
user_sign32 570 (0x68b3b3#32)
user_sign32 571 (0x40688e33#32)
user_sign32 572 (0x5e3e33#32)
user_sign32 573 (0x1c3e2b3#32)
user_sign32 574 (0xf76333#32)
user_sign32 575 (0x1036333#32)

def sites23 : List Nat := [552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575]

theorem part23 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites23) : Certificate m i := by
  simp only [sites23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site552 m profile
  · exact site553 m profile
  · exact site554 m profile
  · exact site555 m profile
  · exact site556 m profile
  · exact site557 m profile
  · exact site558 m profile
  · exact site559 m profile
  · exact site560 m profile
  · exact site561 m profile
  · exact site562 m profile
  · exact site563 m profile
  · exact site564 m profile
  · exact site565 m profile
  · exact site566 m profile
  · exact site567 m profile
  · exact site568 m profile
  · exact site569 m profile
  · exact site570 m profile
  · exact site571 m profile
  · exact site572 m profile
  · exact site573 m profile
  · exact site574 m profile
  · exact site575 m profile

end Discv5.IDSign.RISCV64.Linux
