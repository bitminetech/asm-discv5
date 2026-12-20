import ImportedProofs.Secp256k1Sign.LinuxDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_sign32 144 (0x1f8e8b3#32)
user_sign16 145 (0x8a2#16)
user_sign32 146 (0x494f83#32)
user_sign32 147 (0x1f8e8b3#32)
user_sign16 148 (0x8a2#16)
user_sign32 149 (0x594f83#32)
user_sign32 150 (0x1f8e8b3#32)
user_sign16 151 (0x8a2#16)
user_sign32 152 (0x694f83#32)
user_sign32 153 (0x1f8e8b3#32)
user_sign16 154 (0x8a2#16)
user_sign32 155 (0x794f83#32)
user_sign32 156 (0x1f8e8b3#32)
user_sign32 157 (0x894803#32)
user_sign16 158 (0x822#16)
user_sign32 159 (0x994f83#32)
user_sign32 160 (0x1f86833#32)
user_sign16 161 (0x822#16)
user_sign32 162 (0xa94f83#32)
user_sign32 163 (0x1f86833#32)
user_sign16 164 (0x822#16)
user_sign32 165 (0xb94f83#32)
user_sign32 166 (0x1f86833#32)
user_sign16 167 (0x822#16)

def sites6 : List Nat := [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167]

theorem part6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites6) : Certificate m i := by
  simp only [sites6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site144 m profile
  · exact site145 m profile
  · exact site146 m profile
  · exact site147 m profile
  · exact site148 m profile
  · exact site149 m profile
  · exact site150 m profile
  · exact site151 m profile
  · exact site152 m profile
  · exact site153 m profile
  · exact site154 m profile
  · exact site155 m profile
  · exact site156 m profile
  · exact site157 m profile
  · exact site158 m profile
  · exact site159 m profile
  · exact site160 m profile
  · exact site161 m profile
  · exact site162 m profile
  · exact site163 m profile
  · exact site164 m profile
  · exact site165 m profile
  · exact site166 m profile
  · exact site167 m profile

end Discv5.IDSign.RISCV64.Linux
