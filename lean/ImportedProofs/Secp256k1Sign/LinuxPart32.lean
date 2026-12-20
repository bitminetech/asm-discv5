import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 768 (0x77aa#16)
user_sign16 769 (0x784a#16)
user_sign16 770 (0x78ea#16)
user_sign32 771 (0x2f17#32)
user_sign32 772 (0xbbaf0f13#32)
user_sign32 773 (0xf3303#32)
user_sign32 774 (0xe332b3#32)
user_sign32 775 (0x8f3303#32)
user_sign32 776 (0xf333b3#32)
user_sign32 777 (0x40f30e33#32)
user_sign32 778 (0x5e3e33#32)
user_sign32 779 (0x1c3e2b3#32)
user_sign32 780 (0x10f3303#32)
user_sign32 781 (0x10333b3#32)
user_sign32 782 (0x41030e33#32)
user_sign32 783 (0x5e3e33#32)
user_sign32 784 (0x1c3e2b3#32)
user_sign32 785 (0x18f3303#32)
user_sign32 786 (0x11333b3#32)
user_sign32 787 (0x41130e33#32)
user_sign32 788 (0x5e3e33#32)
user_sign32 789 (0x1c3e2b3#32)
user_sign32 790 (0x405002b3#32)
user_sign32 791 (0xcb303#32)

def sites32 : List Nat := [768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791]

theorem part32 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites32) : Certificate m i := by
  simp only [sites32, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site768 m profile
  · exact site769 m profile
  · exact site770 m profile
  · exact site771 m profile
  · exact site772 m profile
  · exact site773 m profile
  · exact site774 m profile
  · exact site775 m profile
  · exact site776 m profile
  · exact site777 m profile
  · exact site778 m profile
  · exact site779 m profile
  · exact site780 m profile
  · exact site781 m profile
  · exact site782 m profile
  · exact site783 m profile
  · exact site784 m profile
  · exact site785 m profile
  · exact site786 m profile
  · exact site787 m profile
  · exact site788 m profile
  · exact site789 m profile
  · exact site790 m profile
  · exact site791 m profile

end Discv5.IDSign.RISCV64.Linux
