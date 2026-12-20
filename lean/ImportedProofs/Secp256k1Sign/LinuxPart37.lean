import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 888 (0x875f93#32)
user_sign32 889 (0x3f98f23#32)
user_sign32 890 (0x75f93#32)
user_sign32 891 (0x3f98fa3#32)
user_sign16 892 (0x4501#16)
user_sign32 893 (0x3f013083#32)
user_sign32 894 (0x3f813403#32)
user_sign32 895 (0x40013483#32)
user_sign32 896 (0x40813903#32)
user_sign32 897 (0x41013983#32)
user_sign32 898 (0x41813a03#32)
user_sign32 899 (0x42013a83#32)
user_sign32 900 (0x42813b03#32)
user_sign32 901 (0x43013b83#32)
user_sign32 902 (0x43813c03#32)
user_sign32 903 (0x44013c83#32)
user_sign32 904 (0x44813d03#32)
user_sign32 905 (0x45013d83#32)
user_sign32 906 (0x46010113#32)
user_sign16 907 (0x8082#16)

def sites37 : List Nat := [888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907]

theorem part37 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites37) : Certificate m i := by
  simp only [sites37, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site888 m profile
  · exact site889 m profile
  · exact site890 m profile
  · exact site891 m profile
  · exact site892 m profile
  · exact site893 m profile
  · exact site894 m profile
  · exact site895 m profile
  · exact site896 m profile
  · exact site897 m profile
  · exact site898 m profile
  · exact site899 m profile
  · exact site900 m profile
  · exact site901 m profile
  · exact site902 m profile
  · exact site903 m profile
  · exact site904 m profile
  · exact site905 m profile
  · exact site906 m profile
  · exact site907 m profile

end Discv5.IDSign.RISCV64.Linux
