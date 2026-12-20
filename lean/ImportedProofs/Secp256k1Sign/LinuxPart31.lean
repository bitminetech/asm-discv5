import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 744 (0x22028e63#32)
user_sign32 745 (0xa010313#32)
user_sign16 746 (0x83ce#16)
user_sign32 747 (0x2098e93#32)
user_sign16 748 (0x1361#16)
user_sign32 749 (0x734e03#32)
user_sign32 750 (0x1c38023#32)
user_sign32 751 (0x634e03#32)
user_sign32 752 (0x1c380a3#32)
user_sign32 753 (0x534e03#32)
user_sign32 754 (0x1c38123#32)
user_sign32 755 (0x434e03#32)
user_sign32 756 (0x1c381a3#32)
user_sign32 757 (0x334e03#32)
user_sign32 758 (0x1c38223#32)
user_sign32 759 (0x234e03#32)
user_sign32 760 (0x1c382a3#32)
user_sign32 761 (0x134e03#32)
user_sign32 762 (0x1c38323#32)
user_sign32 763 (0x34e03#32)
user_sign32 764 (0x1c383a3#32)
user_sign16 765 (0x3a1#16)
user_sign32 766 (0xfbd39ee3#32)
user_sign16 767 (0x770a#16)

def sites31 : List Nat := [744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767]

theorem part31 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites31) : Certificate m i := by
  simp only [sites31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site744 m profile
  · exact site745 m profile
  · exact site746 m profile
  · exact site747 m profile
  · exact site748 m profile
  · exact site749 m profile
  · exact site750 m profile
  · exact site751 m profile
  · exact site752 m profile
  · exact site753 m profile
  · exact site754 m profile
  · exact site755 m profile
  · exact site756 m profile
  · exact site757 m profile
  · exact site758 m profile
  · exact site759 m profile
  · exact site760 m profile
  · exact site761 m profile
  · exact site762 m profile
  · exact site763 m profile
  · exact site764 m profile
  · exact site765 m profile
  · exact site766 m profile
  · exact site767 m profile

end Discv5.IDSign.RISCV64.Linux
