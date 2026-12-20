import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 648 (0x1328#16)
user_sign16 649 (0x7ac#16)
user_sign16 650 (0x8666#16)
user_sign16 651 (0x16b4#16)
user_sign32 652 (0x544010ef#32)
user_sign16 653 (0x6a8#16)
user_sign16 654 (0x16ac#16)
user_sign16 655 (0x8666#16)
user_sign16 656 (0x734#16)
user_sign32 657 (0x538010ef#32)
user_sign16 658 (0x3a8#16)
user_sign16 659 (0x7ac#16)
user_sign16 660 (0x8666#16)
user_sign16 661 (0x16b4#16)
user_sign32 662 (0x52c010ef#32)
user_sign16 663 (0x728#16)
user_sign16 664 (0x16ac#16)
user_sign16 665 (0x8666#16)
user_sign16 666 (0x1634#16)
user_sign32 667 (0x1b1010ef#32)
user_sign16 668 (0x13a8#16)
user_sign16 669 (0x7ac#16)
user_sign16 670 (0x8666#16)
user_sign16 671 (0x16b4#16)

def sites27 : List Nat := [648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671]

theorem part27 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites27) : Certificate m i := by
  simp only [sites27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site648 m profile
  · exact site649 m profile
  · exact site650 m profile
  · exact site651 m profile
  · exact site652 m profile
  · exact site653 m profile
  · exact site654 m profile
  · exact site655 m profile
  · exact site656 m profile
  · exact site657 m profile
  · exact site658 m profile
  · exact site659 m profile
  · exact site660 m profile
  · exact site661 m profile
  · exact site662 m profile
  · exact site663 m profile
  · exact site664 m profile
  · exact site665 m profile
  · exact site666 m profile
  · exact site667 m profile
  · exact site668 m profile
  · exact site669 m profile
  · exact site670 m profile
  · exact site671 m profile

end Discv5.IDSign.RISCV64.Linux
