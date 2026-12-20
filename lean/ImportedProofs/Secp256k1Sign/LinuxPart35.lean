import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 840 (0x88df93#32)
user_sign32 841 (0x3f98323#32)
user_sign32 842 (0x8df93#32)
user_sign32 843 (0x3f983a3#32)
user_sign32 844 (0x3885f93#32)
user_sign32 845 (0x3f98423#32)
user_sign32 846 (0x3085f93#32)
user_sign32 847 (0x3f984a3#32)
user_sign32 848 (0x2885f93#32)
user_sign32 849 (0x3f98523#32)
user_sign32 850 (0x2085f93#32)
user_sign32 851 (0x3f985a3#32)
user_sign32 852 (0x1885f93#32)
user_sign32 853 (0x3f98623#32)
user_sign32 854 (0x1085f93#32)
user_sign32 855 (0x3f986a3#32)
user_sign32 856 (0x885f93#32)
user_sign32 857 (0x3f98723#32)
user_sign32 858 (0x85f93#32)
user_sign32 859 (0x3f987a3#32)
user_sign32 860 (0x387df93#32)
user_sign32 861 (0x3f98823#32)
user_sign32 862 (0x307df93#32)
user_sign32 863 (0x3f988a3#32)

def sites35 : List Nat := [840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863]

theorem part35 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites35) : Certificate m i := by
  simp only [sites35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site840 m profile
  · exact site841 m profile
  · exact site842 m profile
  · exact site843 m profile
  · exact site844 m profile
  · exact site845 m profile
  · exact site846 m profile
  · exact site847 m profile
  · exact site848 m profile
  · exact site849 m profile
  · exact site850 m profile
  · exact site851 m profile
  · exact site852 m profile
  · exact site853 m profile
  · exact site854 m profile
  · exact site855 m profile
  · exact site856 m profile
  · exact site857 m profile
  · exact site858 m profile
  · exact site859 m profile
  · exact site860 m profile
  · exact site861 m profile
  · exact site862 m profile
  · exact site863 m profile

end Discv5.IDSign.RISCV64.Linux
