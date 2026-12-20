import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 336 (0x3a013c23#32)
user_sign32 337 (0x3c013023#32)
user_sign32 338 (0x48cb283#32)
user_sign32 339 (0x3c513423#32)
user_sign32 340 (0x50cb283#32)
user_sign32 341 (0x3c513823#32)
user_sign32 342 (0x58cb283#32)
user_sign32 343 (0x3c513c23#32)
user_sign32 344 (0x60cb283#32)
user_sign32 345 (0x3e513023#32)
user_sign32 346 (0x2317#32)
user_sign32 347 (0x4030313#32)
user_sign32 348 (0x33283#32)
user_sign32 349 (0x20513423#32)
user_sign32 350 (0x833283#32)
user_sign32 351 (0x20513823#32)
user_sign32 352 (0x1033283#32)
user_sign32 353 (0x20513c23#32)
user_sign32 354 (0x1833283#32)
user_sign32 355 (0x22513023#32)
user_sign32 356 (0x2033283#32)
user_sign32 357 (0x22513423#32)
user_sign32 358 (0x2833283#32)
user_sign32 359 (0x22513823#32)

def sites14 : List Nat := [336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359]

theorem part14 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites14) : Certificate m i := by
  simp only [sites14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site336 m profile
  · exact site337 m profile
  · exact site338 m profile
  · exact site339 m profile
  · exact site340 m profile
  · exact site341 m profile
  · exact site342 m profile
  · exact site343 m profile
  · exact site344 m profile
  · exact site345 m profile
  · exact site346 m profile
  · exact site347 m profile
  · exact site348 m profile
  · exact site349 m profile
  · exact site350 m profile
  · exact site351 m profile
  · exact site352 m profile
  · exact site353 m profile
  · exact site354 m profile
  · exact site355 m profile
  · exact site356 m profile
  · exact site357 m profile
  · exact site358 m profile
  · exact site359 m profile

end Discv5.IDSign.RISCV64.Linux
