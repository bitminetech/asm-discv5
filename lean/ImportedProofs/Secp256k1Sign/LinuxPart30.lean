import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 720 (0x4559#16)
user_sign32 721 (0x280a0763#32)
user_sign16 722 (0x670a#16)
user_sign16 723 (0x67aa#16)
user_sign16 724 (0x684a#16)
user_sign16 725 (0x68ea#16)
user_sign32 726 (0xcb303#32)
user_sign32 727 (0x6732b3#32)
user_sign32 728 (0x8cb303#32)
user_sign32 729 (0x67b3b3#32)
user_sign32 730 (0x40678e33#32)
user_sign32 731 (0x5e3e33#32)
user_sign32 732 (0x1c3e2b3#32)
user_sign32 733 (0x10cb303#32)
user_sign32 734 (0x6833b3#32)
user_sign32 735 (0x40680e33#32)
user_sign32 736 (0x5e3e33#32)
user_sign32 737 (0x1c3e2b3#32)
user_sign32 738 (0x18cb303#32)
user_sign32 739 (0x68b3b3#32)
user_sign32 740 (0x40688e33#32)
user_sign32 741 (0x5e3e33#32)
user_sign32 742 (0x1c3e2b3#32)
user_sign16 743 (0x455d#16)

def sites30 : List Nat := [720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743]

theorem part30 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites30) : Certificate m i := by
  simp only [sites30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site720 m profile
  · exact site721 m profile
  · exact site722 m profile
  · exact site723 m profile
  · exact site724 m profile
  · exact site725 m profile
  · exact site726 m profile
  · exact site727 m profile
  · exact site728 m profile
  · exact site729 m profile
  · exact site730 m profile
  · exact site731 m profile
  · exact site732 m profile
  · exact site733 m profile
  · exact site734 m profile
  · exact site735 m profile
  · exact site736 m profile
  · exact site737 m profile
  · exact site738 m profile
  · exact site739 m profile
  · exact site740 m profile
  · exact site741 m profile
  · exact site742 m profile
  · exact site743 m profile

end Discv5.IDSign.RISCV64.Linux
