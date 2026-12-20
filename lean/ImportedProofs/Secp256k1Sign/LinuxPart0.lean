import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 0 (0xba010113#32)
user_sign32 1 (0x3e113823#32)
user_sign32 2 (0x3e813c23#32)
user_sign32 3 (0x40913023#32)
user_sign32 4 (0x41213423#32)
user_sign32 5 (0x41313823#32)
user_sign32 6 (0x41413c23#32)
user_sign32 7 (0x43513023#32)
user_sign32 8 (0x43613423#32)
user_sign32 9 (0x43713823#32)
user_sign32 10 (0x43813c23#32)
user_sign32 11 (0x45913023#32)
user_sign32 12 (0x45a13423#32)
user_sign32 13 (0x45b13823#32)
user_sign16 14 (0x84aa#16)
user_sign16 15 (0x892e#16)
user_sign16 16 (0x89b2#16)
user_sign32 17 (0x2c97#32)
user_sign32 18 (0x472c8c93#32)
user_sign32 19 (0x4c883#32)
user_sign16 20 (0x8a2#16)
user_sign32 21 (0x14cf83#32)
user_sign32 22 (0x1f8e8b3#32)
user_sign16 23 (0x8a2#16)

def sites0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

theorem part0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites0) : Certificate m i := by
  simp only [sites0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site0 m profile
  · exact site1 m profile
  · exact site2 m profile
  · exact site3 m profile
  · exact site4 m profile
  · exact site5 m profile
  · exact site6 m profile
  · exact site7 m profile
  · exact site8 m profile
  · exact site9 m profile
  · exact site10 m profile
  · exact site11 m profile
  · exact site12 m profile
  · exact site13 m profile
  · exact site14 m profile
  · exact site15 m profile
  · exact site16 m profile
  · exact site17 m profile
  · exact site18 m profile
  · exact site19 m profile
  · exact site20 m profile
  · exact site21 m profile
  · exact site22 m profile
  · exact site23 m profile

end Discv5.IDSign.RISCV64.Linux
