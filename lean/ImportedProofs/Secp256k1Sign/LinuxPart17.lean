import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign16 408 (0x190#16)
user_sign16 409 (0x334#16)
user_sign32 410 (0xc16fd0ef#32)
user_sign16 411 (0x62ba#16)
user_sign16 412 (0xec16#16)
user_sign16 413 (0x62da#16)
user_sign16 414 (0xf016#16)
user_sign16 415 (0x62fa#16)
user_sign16 416 (0xf416#16)
user_sign16 417 (0x729a#16)
user_sign16 418 (0xf816#16)
user_sign32 419 (0x2000293#32)
user_sign16 420 (0xe896#16)
user_sign32 421 (0xc800293#32)
user_sign16 422 (0xe196#16)
user_sign16 423 (0x850a#16)
user_sign16 424 (0x8c#16)
user_sign16 425 (0x190#16)
user_sign16 426 (0x334#16)
user_sign32 427 (0xbeefd0ef#32)
user_sign16 428 (0x62ba#16)
user_sign16 429 (0xec96#16)
user_sign16 430 (0x62da#16)
user_sign16 431 (0xf096#16)

def sites17 : List Nat := [408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431]

theorem part17 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites17) : Certificate m i := by
  simp only [sites17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site408 m profile
  · exact site409 m profile
  · exact site410 m profile
  · exact site411 m profile
  · exact site412 m profile
  · exact site413 m profile
  · exact site414 m profile
  · exact site415 m profile
  · exact site416 m profile
  · exact site417 m profile
  · exact site418 m profile
  · exact site419 m profile
  · exact site420 m profile
  · exact site421 m profile
  · exact site422 m profile
  · exact site423 m profile
  · exact site424 m profile
  · exact site425 m profile
  · exact site426 m profile
  · exact site427 m profile
  · exact site428 m profile
  · exact site429 m profile
  · exact site430 m profile
  · exact site431 m profile

end Discv5.IDSign.RISCV64.Linux
