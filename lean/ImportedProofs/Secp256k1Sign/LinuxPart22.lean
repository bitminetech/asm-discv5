import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 528 (0x1f7e7b3#32)
user_sign16 529 (0x7a2#16)
user_sign32 530 (0x6e14f83#32)
user_sign32 531 (0x1f7e7b3#32)
user_sign16 532 (0x7a2#16)
user_sign32 533 (0x6f14f83#32)
user_sign32 534 (0x1f7e7b3#32)
user_sign32 535 (0x7014703#32)
user_sign16 536 (0x722#16)
user_sign32 537 (0x7114f83#32)
user_sign32 538 (0x1f76733#32)
user_sign16 539 (0x722#16)
user_sign32 540 (0x7214f83#32)
user_sign32 541 (0x1f76733#32)
user_sign16 542 (0x722#16)
user_sign32 543 (0x7314f83#32)
user_sign32 544 (0x1f76733#32)
user_sign16 545 (0x722#16)
user_sign32 546 (0x7414f83#32)
user_sign32 547 (0x1f76733#32)
user_sign16 548 (0x722#16)
user_sign32 549 (0x7514f83#32)
user_sign32 550 (0x1f76733#32)
user_sign16 551 (0x722#16)

def sites22 : List Nat := [528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551]

theorem part22 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites22) : Certificate m i := by
  simp only [sites22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site528 m profile
  · exact site529 m profile
  · exact site530 m profile
  · exact site531 m profile
  · exact site532 m profile
  · exact site533 m profile
  · exact site534 m profile
  · exact site535 m profile
  · exact site536 m profile
  · exact site537 m profile
  · exact site538 m profile
  · exact site539 m profile
  · exact site540 m profile
  · exact site541 m profile
  · exact site542 m profile
  · exact site543 m profile
  · exact site544 m profile
  · exact site545 m profile
  · exact site546 m profile
  · exact site547 m profile
  · exact site548 m profile
  · exact site549 m profile
  · exact site550 m profile
  · exact site551 m profile

end Discv5.IDSign.RISCV64.Linux
