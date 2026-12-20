import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 672 (0x514010ef#32)
user_sign16 673 (0x16a8#16)
user_sign32 674 (0x2597#32)
user_sign32 675 (0xce658593#32)
user_sign16 676 (0x8666#16)
user_sign16 677 (0x734#16)
user_sign32 678 (0x422010ef#32)
user_sign16 679 (0x728#16)
user_sign16 680 (0x162c#16)
user_sign16 681 (0x8666#16)
user_sign16 682 (0x6b4#16)
user_sign32 683 (0x4f6010ef#32)
user_sign16 684 (0x6a8#16)
user_sign16 685 (0x172c#16)
user_sign16 686 (0x8666#16)
user_sign16 687 (0x1634#16)
user_sign32 688 (0x4ea010ef#32)
user_sign32 689 (0x32813703#32)
user_sign32 690 (0x33013783#32)
user_sign32 691 (0x33813803#32)
user_sign32 692 (0x34013883#32)
user_sign32 693 (0x2ee13423#32)
user_sign32 694 (0x2ef13823#32)
user_sign32 695 (0x2f013c23#32)

def sites28 : List Nat := [672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695]

theorem part28 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites28) : Certificate m i := by
  simp only [sites28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site672 m profile
  · exact site673 m profile
  · exact site674 m profile
  · exact site675 m profile
  · exact site676 m profile
  · exact site677 m profile
  · exact site678 m profile
  · exact site679 m profile
  · exact site680 m profile
  · exact site681 m profile
  · exact site682 m profile
  · exact site683 m profile
  · exact site684 m profile
  · exact site685 m profile
  · exact site686 m profile
  · exact site687 m profile
  · exact site688 m profile
  · exact site689 m profile
  · exact site690 m profile
  · exact site691 m profile
  · exact site692 m profile
  · exact site693 m profile
  · exact site694 m profile
  · exact site695 m profile

end Discv5.IDSign.RISCV64.Linux
