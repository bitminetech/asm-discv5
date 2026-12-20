import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 240 (0x41e88e33#32)
user_sign32 241 (0x1de3f33#32)
user_sign32 242 (0x41de0e33#32)
user_sign32 243 (0x1efeeb3#32)
user_sign16 244 (0x1efd#16)
user_sign32 245 (0xe2cf33#32)
user_sign32 246 (0x1df7f33#32)
user_sign32 247 (0x1e74733#32)
user_sign32 248 (0xf34f33#32)
user_sign32 249 (0x1df7f33#32)
user_sign32 250 (0x1e7c7b3#32)
user_sign32 251 (0x103cf33#32)
user_sign32 252 (0x1df7f33#32)
user_sign32 253 (0x1e84833#32)
user_sign32 254 (0x11e4f33#32)
user_sign32 255 (0x1df7f33#32)
user_sign32 256 (0x1e8c8b3#32)
user_sign16 257 (0xe7ba#16)
user_sign16 258 (0xebbe#16)
user_sign16 259 (0xefc2#16)
user_sign16 260 (0xf3c6#16)
user_sign32 261 (0x388df93#32)
user_sign32 262 (0x9f10ca3#32)
user_sign32 263 (0x308df93#32)

def sites10 : List Nat := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263]

theorem part10 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites10) : Certificate m i := by
  simp only [sites10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site240 m profile
  · exact site241 m profile
  · exact site242 m profile
  · exact site243 m profile
  · exact site244 m profile
  · exact site245 m profile
  · exact site246 m profile
  · exact site247 m profile
  · exact site248 m profile
  · exact site249 m profile
  · exact site250 m profile
  · exact site251 m profile
  · exact site252 m profile
  · exact site253 m profile
  · exact site254 m profile
  · exact site255 m profile
  · exact site256 m profile
  · exact site257 m profile
  · exact site258 m profile
  · exact site259 m profile
  · exact site260 m profile
  · exact site261 m profile
  · exact site262 m profile
  · exact site263 m profile

end Discv5.IDSign.RISCV64.Linux
