import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 792 (0xe33eb3#32)
user_sign32 793 (0x40e30733#32)
user_sign32 794 (0x8cb303#32)
user_sign32 795 (0xf33f33#32)
user_sign32 796 (0x40f307b3#32)
user_sign32 797 (0x1d7bfb3#32)
user_sign32 798 (0x41d787b3#32)
user_sign32 799 (0x1ff6eb3#32)
user_sign32 800 (0x10cb303#32)
user_sign32 801 (0x1033f33#32)
user_sign32 802 (0x41030833#32)
user_sign32 803 (0x1d83fb3#32)
user_sign32 804 (0x41d80833#32)
user_sign32 805 (0x1ff6eb3#32)
user_sign32 806 (0x18cb303#32)
user_sign32 807 (0x1133f33#32)
user_sign32 808 (0x411308b3#32)
user_sign32 809 (0x1d8bfb3#32)
user_sign32 810 (0x41d888b3#32)
user_sign32 811 (0x1ff6eb3#32)
user_sign16 812 (0x730a#16)
user_sign32 813 (0x674733#32)
user_sign32 814 (0x577733#32)
user_sign32 815 (0x674733#32)

def sites33 : List Nat := [792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815]

theorem part33 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites33) : Certificate m i := by
  simp only [sites33, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site792 m profile
  · exact site793 m profile
  · exact site794 m profile
  · exact site795 m profile
  · exact site796 m profile
  · exact site797 m profile
  · exact site798 m profile
  · exact site799 m profile
  · exact site800 m profile
  · exact site801 m profile
  · exact site802 m profile
  · exact site803 m profile
  · exact site804 m profile
  · exact site805 m profile
  · exact site806 m profile
  · exact site807 m profile
  · exact site808 m profile
  · exact site809 m profile
  · exact site810 m profile
  · exact site811 m profile
  · exact site812 m profile
  · exact site813 m profile
  · exact site814 m profile
  · exact site815 m profile

end Discv5.IDSign.RISCV64.Linux
