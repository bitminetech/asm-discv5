import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 432 (0x62fa#16)
user_sign16 433 (0xf496#16)
user_sign16 434 (0x729a#16)
user_sign16 435 (0xf896#16)
user_sign32 436 (0xfffa8a93#32)
user_sign32 437 (0x3a0a8163#32)
user_sign32 438 (0x1000293#32)
user_sign32 439 (0x25ae063#32)
user_sign32 440 (0x5a8663#32)
user_sign16 441 (0x4305#16)
user_sign32 442 (0x6100293#32)
user_sign16 443 (0xbf59#16)
user_sign16 444 (0xe102#16)
user_sign16 445 (0xe502#16)
user_sign16 446 (0xe902#16)
user_sign16 447 (0xed02#16)
user_sign16 448 (0xf102#16)
user_sign16 449 (0xf502#16)
user_sign16 450 (0xf902#16)
user_sign16 451 (0xfd02#16)
user_sign32 452 (0x2000293#32)
user_sign16 453 (0xe896#16)
user_sign32 454 (0xc800293#32)
user_sign16 455 (0xe196#16)

def sites18 : List Nat := [432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455]

theorem part18 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites18) : Certificate m i := by
  simp only [sites18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site432 m profile
  · exact site433 m profile
  · exact site434 m profile
  · exact site435 m profile
  · exact site436 m profile
  · exact site437 m profile
  · exact site438 m profile
  · exact site439 m profile
  · exact site440 m profile
  · exact site441 m profile
  · exact site442 m profile
  · exact site443 m profile
  · exact site444 m profile
  · exact site445 m profile
  · exact site446 m profile
  · exact site447 m profile
  · exact site448 m profile
  · exact site449 m profile
  · exact site450 m profile
  · exact site451 m profile
  · exact site452 m profile
  · exact site453 m profile
  · exact site454 m profile
  · exact site455 m profile

end Discv5.IDSign.RISCV64.Linux
