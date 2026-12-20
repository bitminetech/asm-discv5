import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 384 (0x8000293#32)
user_sign16 385 (0xe096#16)
user_sign16 386 (0x42e1#16)
user_sign16 387 (0xe496#16)
user_sign32 388 (0x10102b7#32)
user_sign32 389 (0x10128293#32)
user_sign16 390 (0x2c2#16)
user_sign32 391 (0x10128293#32)
user_sign16 392 (0x2c2#16)
user_sign32 393 (0x10128293#32)
user_sign16 394 (0xec96#16)
user_sign16 395 (0xf096#16)
user_sign16 396 (0xf496#16)
user_sign16 397 (0xf896#16)
user_sign32 398 (0xa13#32)
user_sign32 399 (0x1200a93#32)
user_sign32 400 (0x313#32)
user_sign32 401 (0x6100293#32)
user_sign32 402 (0x6610c23#32)
user_sign16 403 (0xe896#16)
user_sign32 404 (0xc800293#32)
user_sign16 405 (0xe196#16)
user_sign16 406 (0x850a#16)
user_sign16 407 (0x8c#16)

def sites16 : List Nat := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407]

theorem part16 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites16) : Certificate m i := by
  simp only [sites16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site384 m profile
  · exact site385 m profile
  · exact site386 m profile
  · exact site387 m profile
  · exact site388 m profile
  · exact site389 m profile
  · exact site390 m profile
  · exact site391 m profile
  · exact site392 m profile
  · exact site393 m profile
  · exact site394 m profile
  · exact site395 m profile
  · exact site396 m profile
  · exact site397 m profile
  · exact site398 m profile
  · exact site399 m profile
  · exact site400 m profile
  · exact site401 m profile
  · exact site402 m profile
  · exact site403 m profile
  · exact site404 m profile
  · exact site405 m profile
  · exact site406 m profile
  · exact site407 m profile

end Discv5.IDSign.RISCV64.Linux
