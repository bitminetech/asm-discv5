import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 696 (0x31113023#32)
user_sign32 697 (0xf762b3#32)
user_sign32 698 (0x102e2b3#32)
user_sign32 699 (0x112e2b3#32)
user_sign32 700 (0x5032b3#32)
user_sign32 701 (0x17b7b33#32)
user_sign32 702 (0x5b7b33#32)
user_sign32 703 (0x1a4313#32)
user_sign32 704 (0x6b7b33#32)
user_sign32 705 (0x16a6a33#32)
user_sign32 706 (0x416002b3#32)
user_sign32 707 (0x4000313#32)
user_sign16 708 (0x1361#16)
user_sign32 709 (0x6103b3#32)
user_sign32 710 (0x2c83b503#32)
user_sign32 711 (0x803b583#32)
user_sign16 712 (0x8d2d#16)
user_sign32 713 (0x557533#32)
user_sign16 714 (0x8d2d#16)
user_sign32 715 (0x8a3b023#32)
user_sign32 716 (0xfe0313e3#32)
user_sign16 717 (0x4301#16)
user_sign32 718 (0x2100293#32)
user_sign16 719 (0xb131#16)

def sites29 : List Nat := [696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719]

theorem part29 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites29) : Certificate m i := by
  simp only [sites29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site696 m profile
  · exact site697 m profile
  · exact site698 m profile
  · exact site699 m profile
  · exact site700 m profile
  · exact site701 m profile
  · exact site702 m profile
  · exact site703 m profile
  · exact site704 m profile
  · exact site705 m profile
  · exact site706 m profile
  · exact site707 m profile
  · exact site708 m profile
  · exact site709 m profile
  · exact site710 m profile
  · exact site711 m profile
  · exact site712 m profile
  · exact site713 m profile
  · exact site714 m profile
  · exact site715 m profile
  · exact site716 m profile
  · exact site717 m profile
  · exact site718 m profile
  · exact site719 m profile

end Discv5.IDSign.RISCV64.Linux
