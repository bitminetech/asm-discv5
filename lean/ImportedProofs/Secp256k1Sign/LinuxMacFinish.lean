import ImportedProofs.Secp256k1Sign.LinuxMacDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_mac16 finish 0 (0x7151#16)
user_mac16 finish 2 (0xe106#16)
user_mac16 finish 4 (0xe522#16)
user_mac16 finish 6 (0xe926#16)
user_mac16 finish 8 (0xed4a#16)
user_mac16 finish 10 (0xf14e#16)
user_mac16 finish 12 (0xf552#16)
user_mac16 finish 14 (0xf956#16)
user_mac16 finish 16 (0xfd5a#16)
user_mac16 finish 18 (0xe1de#16)
user_mac16 finish 20 (0xe5e2#16)
user_mac16 finish 22 (0xe9e6#16)
user_mac16 finish 24 (0xedea#16)
user_mac16 finish 26 (0xf1ee#16)
user_mac16 finish 28 (0x84ae#16)
user_mac16 finish 30 (0x8932#16)
user_mac16 finish 32 (0x8ac#16)
user_mac32 finish 34 (0x89eff0ef#32)
user_mac32 finish 36 (0x029389ef#32)
user_mac32 finish 38 (0x7800293#32)
user_mac16 finish 40 (0x0780#16)
user_mac16 finish 42 (0xe016#16)
user_mac16 finish 44 (0x42e1#16)
user_mac16 finish 46 (0xe416#16)
user_mac32 finish 48 (0x6000293#32)
user_mac16 finish 50 (0x0600#16)
user_mac16 finish 52 (0xe816#16)
user_mac32 finish 54 (0x1717e37#32)
user_mac16 finish 56 (0x0171#16)
user_mac32 finish 58 (0x171e0e13#32)
user_mac16 finish 60 (0x171e#16)
user_mac16 finish 62 (0xe32#16)
user_mac32 finish 64 (0x717e0e13#32)
user_mac16 finish 66 (0x717e#16)
user_mac16 finish 68 (0xe36#16)
user_mac32 finish 70 (0x2e3e0e13#32)
user_mac16 finish 74 (0xe36#16)
user_mac32 finish 76 (0xc5ce0e13#32)
user_mac32 finish 80 (0x1810e93#32)
user_mac16 finish 82 (0x0181#16)
user_mac32 finish 84 (0x4bf83#32)
user_mac32 finish 88 (0x1cfcfb3#32)
user_mac32 finish 92 (0x1feb023#32)
user_mac16 finish 94 (0x01fe#16)
user_mac32 finish 96 (0x84bf83#32)
user_mac16 finish 98 (0x0084#16)
user_mac32 finish 100 (0x1cfcfb3#32)
user_mac32 finish 104 (0x1feb423#32)
user_mac16 finish 106 (0x01fe#16)
user_mac32 finish 108 (0x104bf83#32)
user_mac16 finish 110 (0x0104#16)
user_mac32 finish 112 (0x1cfcfb3#32)
user_mac32 finish 116 (0x1feb823#32)
user_mac16 finish 118 (0x01fe#16)
user_mac32 finish 120 (0x184bf83#32)
user_mac16 finish 122 (0x0184#16)
user_mac32 finish 124 (0x1cfcfb3#32)
user_mac32 finish 128 (0x1febc23#32)
user_mac16 finish 130 (0x01fe#16)
user_mac32 finish 132 (0x204bf83#32)
user_mac16 finish 134 (0x0204#16)
user_mac32 finish 136 (0x1cfcfb3#32)
user_mac32 finish 140 (0x3feb023#32)
user_mac16 finish 142 (0x03fe#16)
user_mac32 finish 144 (0x284bf83#32)
user_mac16 finish 146 (0x0284#16)
user_mac32 finish 148 (0x1cfcfb3#32)
user_mac32 finish 152 (0x3feb423#32)
user_mac16 finish 154 (0x03fe#16)
user_mac32 finish 156 (0x304bf83#32)
user_mac16 finish 158 (0x0304#16)
user_mac32 finish 160 (0x1cfcfb3#32)
user_mac32 finish 164 (0x3feb823#32)
user_mac16 finish 166 (0x03fe#16)
user_mac32 finish 168 (0x384bf83#32)
user_mac16 finish 170 (0x0384#16)
user_mac32 finish 172 (0x1cfcfb3#32)
user_mac32 finish 176 (0x3febc23#32)
user_mac16 finish 178 (0x03fe#16)
user_mac16 finish 180 (0x850a#16)
user_mac16 finish 182 (0x85ca#16)
user_mac32 finish 184 (0x808ff0ef#32)
user_mac16 finish 188 (0x608a#16)
user_mac16 finish 190 (0x642a#16)
user_mac16 finish 192 (0x64ca#16)
user_mac16 finish 194 (0x696a#16)
user_mac16 finish 196 (0x798a#16)
user_mac16 finish 198 (0x7a2a#16)
user_mac16 finish 200 (0x7aca#16)
user_mac16 finish 202 (0x7b6a#16)
user_mac16 finish 204 (0x6b8e#16)
user_mac16 finish 206 (0x6c2e#16)
user_mac16 finish 208 (0x6cce#16)
user_mac16 finish 210 (0x6d6e#16)
user_mac16 finish 212 (0x7d8e#16)
user_mac16 finish 214 (0x616d#16)
user_mac16 finish 216 (0x8082#16)

def finishSites : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 74, 76, 80, 82, 84, 88, 92, 94, 96, 98, 100, 104, 106, 108, 110, 112, 116, 118, 120, 122, 124, 128, 130, 132, 134, 136, 140, 142, 144, 146, 148, 152, 154, 156, 158, 160, 164, 166, 168, 170, 172, 176, 178, 180, 182, 184, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216]

theorem finish_decoded (m : RegisterMachine) (profile : UserDecodeProfile m)
    (off : Nat) (h : off ∈ acceptedOffsets finish) : HMACImageDecodeAt finish m off := by
  have all : (acceptedOffsets finish).all finishSites.contains = true := by decide +kernel
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp all _ h)
  simp only [finishSites,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finish0 m profile
  · exact finish2 m profile
  · exact finish4 m profile
  · exact finish6 m profile
  · exact finish8 m profile
  · exact finish10 m profile
  · exact finish12 m profile
  · exact finish14 m profile
  · exact finish16 m profile
  · exact finish18 m profile
  · exact finish20 m profile
  · exact finish22 m profile
  · exact finish24 m profile
  · exact finish26 m profile
  · exact finish28 m profile
  · exact finish30 m profile
  · exact finish32 m profile
  · exact finish34 m profile
  · exact finish36 m profile
  · exact finish38 m profile
  · exact finish40 m profile
  · exact finish42 m profile
  · exact finish44 m profile
  · exact finish46 m profile
  · exact finish48 m profile
  · exact finish50 m profile
  · exact finish52 m profile
  · exact finish54 m profile
  · exact finish56 m profile
  · exact finish58 m profile
  · exact finish60 m profile
  · exact finish62 m profile
  · exact finish64 m profile
  · exact finish66 m profile
  · exact finish68 m profile
  · exact finish70 m profile
  · exact finish74 m profile
  · exact finish76 m profile
  · exact finish80 m profile
  · exact finish82 m profile
  · exact finish84 m profile
  · exact finish88 m profile
  · exact finish92 m profile
  · exact finish94 m profile
  · exact finish96 m profile
  · exact finish98 m profile
  · exact finish100 m profile
  · exact finish104 m profile
  · exact finish106 m profile
  · exact finish108 m profile
  · exact finish110 m profile
  · exact finish112 m profile
  · exact finish116 m profile
  · exact finish118 m profile
  · exact finish120 m profile
  · exact finish122 m profile
  · exact finish124 m profile
  · exact finish128 m profile
  · exact finish130 m profile
  · exact finish132 m profile
  · exact finish134 m profile
  · exact finish136 m profile
  · exact finish140 m profile
  · exact finish142 m profile
  · exact finish144 m profile
  · exact finish146 m profile
  · exact finish148 m profile
  · exact finish152 m profile
  · exact finish154 m profile
  · exact finish156 m profile
  · exact finish158 m profile
  · exact finish160 m profile
  · exact finish164 m profile
  · exact finish166 m profile
  · exact finish168 m profile
  · exact finish170 m profile
  · exact finish172 m profile
  · exact finish176 m profile
  · exact finish178 m profile
  · exact finish180 m profile
  · exact finish182 m profile
  · exact finish184 m profile
  · exact finish188 m profile
  · exact finish190 m profile
  · exact finish192 m profile
  · exact finish194 m profile
  · exact finish196 m profile
  · exact finish198 m profile
  · exact finish200 m profile
  · exact finish202 m profile
  · exact finish204 m profile
  · exact finish206 m profile
  · exact finish208 m profile
  · exact finish210 m profile
  · exact finish212 m profile
  · exact finish214 m profile
  · exact finish216 m profile

end Discv5.IDSign.RISCV64.Linux
