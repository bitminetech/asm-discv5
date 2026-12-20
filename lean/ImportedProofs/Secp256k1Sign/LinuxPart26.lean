import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 624 (0x1df7f33#32)
user_sign32 625 (0x1e74733#32)
user_sign32 626 (0xf34f33#32)
user_sign32 627 (0x1df7f33#32)
user_sign32 628 (0x1e7c7b3#32)
user_sign32 629 (0x103cf33#32)
user_sign32 630 (0x1df7f33#32)
user_sign32 631 (0x1e84833#32)
user_sign32 632 (0x11e4f33#32)
user_sign32 633 (0x1df7f33#32)
user_sign32 634 (0x1e8c8b3#32)
user_sign32 635 (0xf76533#32)
user_sign32 636 (0x1056533#32)
user_sign32 637 (0x1156533#32)
user_sign32 638 (0xa03bb3#32)
user_sign32 639 (0x30e13423#32)
user_sign32 640 (0x30f13823#32)
user_sign32 641 (0x31013c23#32)
user_sign32 642 (0x33113023#32)
user_sign16 643 (0x628#16)
user_sign16 644 (0x7ac#16)
user_sign16 645 (0x8666#16)
user_sign16 646 (0x6b4#16)
user_sign32 647 (0x550010ef#32)

def sites26 : List Nat := [624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647]

theorem part26 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites26) : Certificate m i := by
  simp only [sites26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site624 m profile
  · exact site625 m profile
  · exact site626 m profile
  · exact site627 m profile
  · exact site628 m profile
  · exact site629 m profile
  · exact site630 m profile
  · exact site631 m profile
  · exact site632 m profile
  · exact site633 m profile
  · exact site634 m profile
  · exact site635 m profile
  · exact site636 m profile
  · exact site637 m profile
  · exact site638 m profile
  · exact site639 m profile
  · exact site640 m profile
  · exact site641 m profile
  · exact site642 m profile
  · exact site643 m profile
  · exact site644 m profile
  · exact site645 m profile
  · exact site646 m profile
  · exact site647 m profile

end Discv5.IDSign.RISCV64.Linux
