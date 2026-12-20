import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 576 (0x1136333#32)
user_sign32 577 (0x603333#32)
user_sign32 578 (0x62fb33#32)
user_sign32 579 (0x416002b3#32)
user_sign32 580 (0x577733#32)
user_sign32 581 (0x57f7b3#32)
user_sign32 582 (0x587833#32)
user_sign32 583 (0x58f8b3#32)
user_sign32 584 (0x1b4313#32)
user_sign32 585 (0x676733#32)
user_sign16 586 (0xf7ba#16)
user_sign16 587 (0xfbbe#16)
user_sign16 588 (0xffc2#16)
user_sign32 589 (0x21113023#32)
user_sign16 590 (0x14b0#16)
user_sign16 591 (0x13ac#16)
user_sign16 592 (0x428#16)
user_sign32 593 (0x6cb000ef#32)
user_sign16 594 (0x14a8#16)
user_sign16 595 (0x5ac#16)
user_sign32 596 (0x4b2010ef#32)
user_sign32 597 (0x2c813703#32)
user_sign32 598 (0x2d013783#32)
user_sign32 599 (0x2d813803#32)

def sites24 : List Nat := [576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599]

theorem part24 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites24) : Certificate m i := by
  simp only [sites24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site576 m profile
  · exact site577 m profile
  · exact site578 m profile
  · exact site579 m profile
  · exact site580 m profile
  · exact site581 m profile
  · exact site582 m profile
  · exact site583 m profile
  · exact site584 m profile
  · exact site585 m profile
  · exact site586 m profile
  · exact site587 m profile
  · exact site588 m profile
  · exact site589 m profile
  · exact site590 m profile
  · exact site591 m profile
  · exact site592 m profile
  · exact site593 m profile
  · exact site594 m profile
  · exact site595 m profile
  · exact site596 m profile
  · exact site597 m profile
  · exact site598 m profile
  · exact site599 m profile

end Discv5.IDSign.RISCV64.Linux
