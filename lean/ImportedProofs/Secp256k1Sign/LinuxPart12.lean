import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 288 (0xbf10323#32)
user_sign32 289 (0x885f93#32)
user_sign32 290 (0xbf103a3#32)
user_sign32 291 (0x85f93#32)
user_sign32 292 (0xbf10423#32)
user_sign32 293 (0x387df93#32)
user_sign32 294 (0xbf104a3#32)
user_sign32 295 (0x307df93#32)
user_sign32 296 (0xbf10523#32)
user_sign32 297 (0x287df93#32)
user_sign32 298 (0xbf105a3#32)
user_sign32 299 (0x207df93#32)
user_sign32 300 (0xbf10623#32)
user_sign32 301 (0x187df93#32)
user_sign32 302 (0xbf106a3#32)
user_sign32 303 (0x107df93#32)
user_sign32 304 (0xbf10723#32)
user_sign32 305 (0x87df93#32)
user_sign32 306 (0xbf107a3#32)
user_sign32 307 (0x7df93#32)
user_sign32 308 (0xbf10823#32)
user_sign32 309 (0x3875f93#32)
user_sign32 310 (0xbf108a3#32)
user_sign32 311 (0x3075f93#32)

def sites12 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311]

theorem part12 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites12) : Certificate m i := by
  simp only [sites12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site288 m profile
  · exact site289 m profile
  · exact site290 m profile
  · exact site291 m profile
  · exact site292 m profile
  · exact site293 m profile
  · exact site294 m profile
  · exact site295 m profile
  · exact site296 m profile
  · exact site297 m profile
  · exact site298 m profile
  · exact site299 m profile
  · exact site300 m profile
  · exact site301 m profile
  · exact site302 m profile
  · exact site303 m profile
  · exact site304 m profile
  · exact site305 m profile
  · exact site306 m profile
  · exact site307 m profile
  · exact site308 m profile
  · exact site309 m profile
  · exact site310 m profile
  · exact site311 m profile

end Discv5.IDSign.RISCV64.Linux
