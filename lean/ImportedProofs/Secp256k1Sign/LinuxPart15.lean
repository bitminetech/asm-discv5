import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 360 (0x3033283#32)
user_sign32 361 (0x22513c23#32)
user_sign32 362 (0x3833283#32)
user_sign32 363 (0x24513023#32)
user_sign32 364 (0x2317#32)
user_sign32 365 (0xf2830313#32)
user_sign32 366 (0x2833283#32)
user_sign32 367 (0x24513423#32)
user_sign32 368 (0x3033283#32)
user_sign32 369 (0x24513823#32)
user_sign32 370 (0x3833283#32)
user_sign32 371 (0x24513c23#32)
user_sign32 372 (0x4033283#32)
user_sign32 373 (0x26513023#32)
user_sign32 374 (0x3800293#32)
user_sign16 375 (0xe016#16)
user_sign16 376 (0x42e1#16)
user_sign16 377 (0xe416#16)
user_sign32 378 (0x2000293#32)
user_sign16 379 (0xe816#16)
user_sign16 380 (0xec02#16)
user_sign16 381 (0xf002#16)
user_sign16 382 (0xf402#16)
user_sign16 383 (0xf802#16)

def sites15 : List Nat := [360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]

theorem part15 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites15) : Certificate m i := by
  simp only [sites15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site360 m profile
  · exact site361 m profile
  · exact site362 m profile
  · exact site363 m profile
  · exact site364 m profile
  · exact site365 m profile
  · exact site366 m profile
  · exact site367 m profile
  · exact site368 m profile
  · exact site369 m profile
  · exact site370 m profile
  · exact site371 m profile
  · exact site372 m profile
  · exact site373 m profile
  · exact site374 m profile
  · exact site375 m profile
  · exact site376 m profile
  · exact site377 m profile
  · exact site378 m profile
  · exact site379 m profile
  · exact site380 m profile
  · exact site381 m profile
  · exact site382 m profile
  · exact site383 m profile

end Discv5.IDSign.RISCV64.Linux
