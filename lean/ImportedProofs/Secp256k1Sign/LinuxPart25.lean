import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 600 (0x2e013883#32)
user_sign32 601 (0xcbf03#32)
user_sign32 602 (0x1e73eb3#32)
user_sign32 603 (0x41e702b3#32)
user_sign32 604 (0x8cbf03#32)
user_sign32 605 (0x1e7bfb3#32)
user_sign32 606 (0x41e78333#32)
user_sign32 607 (0x1d33f33#32)
user_sign32 608 (0x41d30333#32)
user_sign32 609 (0x1efeeb3#32)
user_sign32 610 (0x10cbf03#32)
user_sign32 611 (0x1e83fb3#32)
user_sign32 612 (0x41e803b3#32)
user_sign32 613 (0x1d3bf33#32)
user_sign32 614 (0x41d383b3#32)
user_sign32 615 (0x1efeeb3#32)
user_sign32 616 (0x18cbf03#32)
user_sign32 617 (0x1e8bfb3#32)
user_sign32 618 (0x41e88e33#32)
user_sign32 619 (0x1de3f33#32)
user_sign32 620 (0x41de0e33#32)
user_sign32 621 (0x1efeeb3#32)
user_sign16 622 (0x1efd#16)
user_sign32 623 (0xe2cf33#32)

def sites25 : List Nat := [600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623]

theorem part25 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites25) : Certificate m i := by
  simp only [sites25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site600 m profile
  · exact site601 m profile
  · exact site602 m profile
  · exact site603 m profile
  · exact site604 m profile
  · exact site605 m profile
  · exact site606 m profile
  · exact site607 m profile
  · exact site608 m profile
  · exact site609 m profile
  · exact site610 m profile
  · exact site611 m profile
  · exact site612 m profile
  · exact site613 m profile
  · exact site614 m profile
  · exact site615 m profile
  · exact site616 m profile
  · exact site617 m profile
  · exact site618 m profile
  · exact site619 m profile
  · exact site620 m profile
  · exact site621 m profile
  · exact site622 m profile
  · exact site623 m profile

end Discv5.IDSign.RISCV64.Linux
