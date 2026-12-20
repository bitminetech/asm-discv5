import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 864 (0x287df93#32)
user_sign32 865 (0x3f98923#32)
user_sign32 866 (0x207df93#32)
user_sign32 867 (0x3f989a3#32)
user_sign32 868 (0x187df93#32)
user_sign32 869 (0x3f98a23#32)
user_sign32 870 (0x107df93#32)
user_sign32 871 (0x3f98aa3#32)
user_sign32 872 (0x87df93#32)
user_sign32 873 (0x3f98b23#32)
user_sign32 874 (0x7df93#32)
user_sign32 875 (0x3f98ba3#32)
user_sign32 876 (0x3875f93#32)
user_sign32 877 (0x3f98c23#32)
user_sign32 878 (0x3075f93#32)
user_sign32 879 (0x3f98ca3#32)
user_sign32 880 (0x2875f93#32)
user_sign32 881 (0x3f98d23#32)
user_sign32 882 (0x2075f93#32)
user_sign32 883 (0x3f98da3#32)
user_sign32 884 (0x1875f93#32)
user_sign32 885 (0x3f98e23#32)
user_sign32 886 (0x1075f93#32)
user_sign32 887 (0x3f98ea3#32)

def sites36 : List Nat := [864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887]

theorem part36 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites36) : Certificate m i := by
  simp only [sites36, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site864 m profile
  · exact site865 m profile
  · exact site866 m profile
  · exact site867 m profile
  · exact site868 m profile
  · exact site869 m profile
  · exact site870 m profile
  · exact site871 m profile
  · exact site872 m profile
  · exact site873 m profile
  · exact site874 m profile
  · exact site875 m profile
  · exact site876 m profile
  · exact site877 m profile
  · exact site878 m profile
  · exact site879 m profile
  · exact site880 m profile
  · exact site881 m profile
  · exact site882 m profile
  · exact site883 m profile
  · exact site884 m profile
  · exact site885 m profile
  · exact site886 m profile
  · exact site887 m profile

end Discv5.IDSign.RISCV64.Linux
