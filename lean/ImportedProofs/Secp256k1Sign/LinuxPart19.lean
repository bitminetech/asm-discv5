import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 456 (0x850a#16)
user_sign16 457 (0x8c#16)
user_sign16 458 (0x190#16)
user_sign16 459 (0x334#16)
user_sign32 460 (0xb9afd0ef#32)
user_sign16 461 (0x62ba#16)
user_sign16 462 (0xec96#16)
user_sign16 463 (0x62da#16)
user_sign16 464 (0xf096#16)
user_sign16 465 (0x62fa#16)
user_sign16 466 (0xf496#16)
user_sign16 467 (0x729a#16)
user_sign16 468 (0xf896#16)
user_sign32 469 (0x5814883#32)
user_sign16 470 (0x8a2#16)
user_sign32 471 (0x5914f83#32)
user_sign32 472 (0x1f8e8b3#32)
user_sign16 473 (0x8a2#16)
user_sign32 474 (0x5a14f83#32)
user_sign32 475 (0x1f8e8b3#32)
user_sign16 476 (0x8a2#16)
user_sign32 477 (0x5b14f83#32)
user_sign32 478 (0x1f8e8b3#32)
user_sign16 479 (0x8a2#16)

def sites19 : List Nat := [456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479]

theorem part19 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites19) : Certificate m i := by
  simp only [sites19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site456 m profile
  · exact site457 m profile
  · exact site458 m profile
  · exact site459 m profile
  · exact site460 m profile
  · exact site461 m profile
  · exact site462 m profile
  · exact site463 m profile
  · exact site464 m profile
  · exact site465 m profile
  · exact site466 m profile
  · exact site467 m profile
  · exact site468 m profile
  · exact site469 m profile
  · exact site470 m profile
  · exact site471 m profile
  · exact site472 m profile
  · exact site473 m profile
  · exact site474 m profile
  · exact site475 m profile
  · exact site476 m profile
  · exact site477 m profile
  · exact site478 m profile
  · exact site479 m profile

end Discv5.IDSign.RISCV64.Linux
