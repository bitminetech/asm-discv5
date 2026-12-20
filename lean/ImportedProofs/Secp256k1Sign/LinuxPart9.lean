import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 216 (0x1f76733#32)
user_sign16 217 (0x722#16)
user_sign32 218 (0x1e94f83#32)
user_sign32 219 (0x1f76733#32)
user_sign16 220 (0x722#16)
user_sign32 221 (0x1f94f83#32)
user_sign32 222 (0x1f76733#32)
user_sign32 223 (0xcbf03#32)
user_sign32 224 (0x1e73eb3#32)
user_sign32 225 (0x41e702b3#32)
user_sign32 226 (0x8cbf03#32)
user_sign32 227 (0x1e7bfb3#32)
user_sign32 228 (0x41e78333#32)
user_sign32 229 (0x1d33f33#32)
user_sign32 230 (0x41d30333#32)
user_sign32 231 (0x1efeeb3#32)
user_sign32 232 (0x10cbf03#32)
user_sign32 233 (0x1e83fb3#32)
user_sign32 234 (0x41e803b3#32)
user_sign32 235 (0x1d3bf33#32)
user_sign32 236 (0x41d383b3#32)
user_sign32 237 (0x1efeeb3#32)
user_sign32 238 (0x18cbf03#32)
user_sign32 239 (0x1e8bfb3#32)

def sites9 : List Nat := [216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]

theorem part9 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites9) : Certificate m i := by
  simp only [sites9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site216 m profile
  · exact site217 m profile
  · exact site218 m profile
  · exact site219 m profile
  · exact site220 m profile
  · exact site221 m profile
  · exact site222 m profile
  · exact site223 m profile
  · exact site224 m profile
  · exact site225 m profile
  · exact site226 m profile
  · exact site227 m profile
  · exact site228 m profile
  · exact site229 m profile
  · exact site230 m profile
  · exact site231 m profile
  · exact site232 m profile
  · exact site233 m profile
  · exact site234 m profile
  · exact site235 m profile
  · exact site236 m profile
  · exact site237 m profile
  · exact site238 m profile
  · exact site239 m profile

end Discv5.IDSign.RISCV64.Linux
