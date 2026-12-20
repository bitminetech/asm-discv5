import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 816 (0x732a#16)
user_sign32 817 (0x67c7b3#32)
user_sign32 818 (0x57f7b3#32)
user_sign32 819 (0x67c7b3#32)
user_sign16 820 (0x734a#16)
user_sign32 821 (0x684833#32)
user_sign32 822 (0x587833#32)
user_sign32 823 (0x684833#32)
user_sign16 824 (0x736a#16)
user_sign32 825 (0x68c8b3#32)
user_sign32 826 (0x58f8b3#32)
user_sign32 827 (0x68c8b3#32)
user_sign32 828 (0x388df93#32)
user_sign32 829 (0x3f98023#32)
user_sign32 830 (0x308df93#32)
user_sign32 831 (0x3f980a3#32)
user_sign32 832 (0x288df93#32)
user_sign32 833 (0x3f98123#32)
user_sign32 834 (0x208df93#32)
user_sign32 835 (0x3f981a3#32)
user_sign32 836 (0x188df93#32)
user_sign32 837 (0x3f98223#32)
user_sign32 838 (0x108df93#32)
user_sign32 839 (0x3f982a3#32)

def sites34 : List Nat := [816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839]

theorem part34 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites34) : Certificate m i := by
  simp only [sites34, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site816 m profile
  · exact site817 m profile
  · exact site818 m profile
  · exact site819 m profile
  · exact site820 m profile
  · exact site821 m profile
  · exact site822 m profile
  · exact site823 m profile
  · exact site824 m profile
  · exact site825 m profile
  · exact site826 m profile
  · exact site827 m profile
  · exact site828 m profile
  · exact site829 m profile
  · exact site830 m profile
  · exact site831 m profile
  · exact site832 m profile
  · exact site833 m profile
  · exact site834 m profile
  · exact site835 m profile
  · exact site836 m profile
  · exact site837 m profile
  · exact site838 m profile
  · exact site839 m profile

end Discv5.IDSign.RISCV64.Linux
