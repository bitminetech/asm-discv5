import ImportedProofs.Secp256k1Sign.LinuxMacDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_mac16 entry 0 (0x7171#16)
user_mac16 entry 2 (0xe086#16)
user_mac16 entry 4 (0xe4a2#16)
user_mac16 entry 6 (0xe8a6#16)
user_mac16 entry 8 (0xecca#16)
user_mac16 entry 10 (0xf0ce#16)
user_mac16 entry 12 (0xf4d2#16)
user_mac16 entry 14 (0xf8d6#16)
user_mac16 entry 16 (0xfcda#16)
user_mac16 entry 18 (0xe15e#16)
user_mac16 entry 20 (0xe562#16)
user_mac16 entry 22 (0xe966#16)
user_mac16 entry 24 (0xed6a#16)
user_mac16 entry 26 (0xf16e#16)
user_mac16 entry 28 (0x84aa#16)
user_mac16 entry 30 (0x892e#16)
user_mac16 entry 32 (0x89b2#16)
user_mac16 entry 34 (0x8a36#16)
user_mac16 entry 36 (0x4505#16)
user_mac32 entry 38 (0x9b283#32)
user_mac32 entry 42 (0x1093303#32)
user_mac16 entry 44 (0x0109#16)
user_mac32 entry 46 (0x6000393#32)
user_mac16 entry 48 (0x0600#16)
user_mac32 entry 50 (0xe72e063#32)
user_mac16 entry 52 (0x0e72#16)
user_mac32 entry 54 (0x407282b3#32)
user_mac32 entry 58 (0xc62ec63#32)
user_mac16 entry 60 (0x0c62#16)
user_mac16 entry 62 (0x8526#16)
user_mac16 entry 64 (0x858a#16)
user_mac32 entry 66 (0x2ee000ef#32)
user_mac32 entry 70 (0x9b283#32)
user_mac16 entry 74 (0x12e1#16)
user_mac32 entry 76 (0x59b423#32)
user_mac16 entry 80 (0x42e1#16)
user_mac32 entry 82 (0x59b823#32)
user_mac32 entry 86 (0x1093303#32)
user_mac16 entry 88 (0x0109#16)
user_mac32 entry 90 (0x4030293#32)
user_mac32 entry 94 (0x59bc23#32)
user_mac32 entry 98 (0xd8ee37#32)
user_mac16 entry 100 (0x00d8#16)
user_mac32 entry 102 (0x8d9e0e13#32)
user_mac16 entry 104 (0x8d9e#16)
user_mac16 entry 106 (0xe36#16)
user_mac32 entry 108 (0xb1be0e13#32)
user_mac16 entry 112 (0xe36#16)
user_mac32 entry 114 (0x363e0e13#32)
user_mac16 entry 118 (0xe32#16)
user_mac32 entry 120 (0x636e0e13#32)
user_mac16 entry 122 (0x636e#16)
user_mac32 entry 124 (0x2098e93#32)
user_mac16 entry 126 (0x0209#16)
user_mac16 entry 128 (0x6f82#16)
user_mac32 entry 130 (0x1cfcfb3#32)
user_mac32 entry 134 (0x1feb023#32)
user_mac16 entry 136 (0x01fe#16)
user_mac16 entry 138 (0x6fa2#16)
user_mac32 entry 140 (0x1cfcfb3#32)
user_mac32 entry 144 (0x1feb423#32)
user_mac16 entry 146 (0x01fe#16)
user_mac16 entry 148 (0x6fc2#16)
user_mac32 entry 150 (0x1cfcfb3#32)
user_mac32 entry 154 (0x1feb823#32)
user_mac16 entry 156 (0x01fe#16)
user_mac16 entry 158 (0x6fe2#16)
user_mac32 entry 160 (0x1cfcfb3#32)
user_mac32 entry 164 (0x1febc23#32)
user_mac16 entry 166 (0x01fe#16)
user_mac16 entry 168 (0x7f82#16)
user_mac32 entry 170 (0x1cfcfb3#32)
user_mac32 entry 174 (0x3feb023#32)
user_mac16 entry 176 (0x03fe#16)
user_mac16 entry 178 (0x7fa2#16)
user_mac32 entry 180 (0x1cfcfb3#32)
user_mac32 entry 184 (0x3feb423#32)
user_mac16 entry 186 (0x03fe#16)
user_mac16 entry 188 (0x7fc2#16)
user_mac32 entry 190 (0x1cfcfb3#32)
user_mac32 entry 194 (0x3feb823#32)
user_mac16 entry 196 (0x03fe#16)
user_mac16 entry 198 (0x7fe2#16)
user_mac32 entry 200 (0x1cfcfb3#32)
user_mac32 entry 204 (0x3febc23#32)
user_mac16 entry 206 (0x03fe#16)
user_mac32 entry 208 (0x893f03#32)
user_mac16 entry 210 (0x0089#16)
user_mac16 entry 212 (0x9f4a#16)
user_mac32 entry 214 (0x6098e93#32)
user_mac16 entry 216 (0x0609#16)
user_mac16 entry 218 (0x4fa1#16)
user_mac32 entry 220 (0x1f36a63#32)
user_mac32 entry 224 (0xf3f83#32)
user_mac32 entry 228 (0x1feb023#32)
user_mac16 entry 230 (0x01fe#16)
user_mac16 entry 232 (0xf21#16)
user_mac16 entry 234 (0xea1#16)
user_mac16 entry 236 (0x1361#16)
user_mac16 entry 238 (0xb7f5#16)
user_mac32 entry 240 (0x30a63#32)
user_mac32 entry 244 (0xf4f83#32)
user_mac32 entry 248 (0x1fe8023#32)
user_mac16 entry 250 (0x01fe#16)
user_mac16 entry 252 (0xf05#16)
user_mac16 entry 254 (0xe85#16)
user_mac16 entry 256 (0x137d#16)
user_mac16 entry 258 (0xb7fd#16)
user_mac32 entry 260 (0x898513#32)
user_mac16 entry 262 (0x0089#16)
user_mac16 entry 264 (0x858a#16)
user_mac16 entry 266 (0x8652#16)
user_mac32 entry 268 (0x2d4000ef#32)
user_mac16 entry 272 (0x4501#16)
user_mac16 entry 274 (0x6086#16)
user_mac16 entry 276 (0x6426#16)
user_mac16 entry 278 (0x64c6#16)
user_mac16 entry 280 (0x6966#16)
user_mac16 entry 282 (0x7986#16)
user_mac16 entry 284 (0x7a26#16)
user_mac16 entry 286 (0x7ac6#16)
user_mac16 entry 288 (0x7b66#16)
user_mac16 entry 290 (0x6b8a#16)
user_mac16 entry 292 (0x6c2a#16)
user_mac16 entry 294 (0x6cca#16)
user_mac16 entry 296 (0x6d6a#16)
user_mac16 entry 298 (0x7d8a#16)
user_mac16 entry 300 (0x614d#16)
user_mac16 entry 302 (0x8082#16)

def entrySites : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 42, 44, 46, 48, 50, 52, 54, 58, 60, 62, 64, 66, 70, 74, 76, 80, 82, 86, 88, 90, 94, 98, 100, 102, 104, 106, 108, 112, 114, 118, 120, 122, 124, 126, 128, 130, 134, 136, 138, 140, 144, 146, 148, 150, 154, 156, 158, 160, 164, 166, 168, 170, 174, 176, 178, 180, 184, 186, 188, 190, 194, 196, 198, 200, 204, 206, 208, 210, 212, 214, 216, 218, 220, 224, 228, 230, 232, 234, 236, 238, 240, 244, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302]

theorem entry_decoded (m : RegisterMachine) (profile : UserDecodeProfile m)
    (off : Nat) (h : off ∈ acceptedOffsets entry) : HMACImageDecodeAt entry m off := by
  have all : (acceptedOffsets entry).all entrySites.contains = true := by decide +kernel
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp all _ h)
  simp only [entrySites,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry0 m profile
  · exact entry2 m profile
  · exact entry4 m profile
  · exact entry6 m profile
  · exact entry8 m profile
  · exact entry10 m profile
  · exact entry12 m profile
  · exact entry14 m profile
  · exact entry16 m profile
  · exact entry18 m profile
  · exact entry20 m profile
  · exact entry22 m profile
  · exact entry24 m profile
  · exact entry26 m profile
  · exact entry28 m profile
  · exact entry30 m profile
  · exact entry32 m profile
  · exact entry34 m profile
  · exact entry36 m profile
  · exact entry38 m profile
  · exact entry42 m profile
  · exact entry44 m profile
  · exact entry46 m profile
  · exact entry48 m profile
  · exact entry50 m profile
  · exact entry52 m profile
  · exact entry54 m profile
  · exact entry58 m profile
  · exact entry60 m profile
  · exact entry62 m profile
  · exact entry64 m profile
  · exact entry66 m profile
  · exact entry70 m profile
  · exact entry74 m profile
  · exact entry76 m profile
  · exact entry80 m profile
  · exact entry82 m profile
  · exact entry86 m profile
  · exact entry88 m profile
  · exact entry90 m profile
  · exact entry94 m profile
  · exact entry98 m profile
  · exact entry100 m profile
  · exact entry102 m profile
  · exact entry104 m profile
  · exact entry106 m profile
  · exact entry108 m profile
  · exact entry112 m profile
  · exact entry114 m profile
  · exact entry118 m profile
  · exact entry120 m profile
  · exact entry122 m profile
  · exact entry124 m profile
  · exact entry126 m profile
  · exact entry128 m profile
  · exact entry130 m profile
  · exact entry134 m profile
  · exact entry136 m profile
  · exact entry138 m profile
  · exact entry140 m profile
  · exact entry144 m profile
  · exact entry146 m profile
  · exact entry148 m profile
  · exact entry150 m profile
  · exact entry154 m profile
  · exact entry156 m profile
  · exact entry158 m profile
  · exact entry160 m profile
  · exact entry164 m profile
  · exact entry166 m profile
  · exact entry168 m profile
  · exact entry170 m profile
  · exact entry174 m profile
  · exact entry176 m profile
  · exact entry178 m profile
  · exact entry180 m profile
  · exact entry184 m profile
  · exact entry186 m profile
  · exact entry188 m profile
  · exact entry190 m profile
  · exact entry194 m profile
  · exact entry196 m profile
  · exact entry198 m profile
  · exact entry200 m profile
  · exact entry204 m profile
  · exact entry206 m profile
  · exact entry208 m profile
  · exact entry210 m profile
  · exact entry212 m profile
  · exact entry214 m profile
  · exact entry216 m profile
  · exact entry218 m profile
  · exact entry220 m profile
  · exact entry224 m profile
  · exact entry228 m profile
  · exact entry230 m profile
  · exact entry232 m profile
  · exact entry234 m profile
  · exact entry236 m profile
  · exact entry238 m profile
  · exact entry240 m profile
  · exact entry244 m profile
  · exact entry248 m profile
  · exact entry250 m profile
  · exact entry252 m profile
  · exact entry254 m profile
  · exact entry256 m profile
  · exact entry258 m profile
  · exact entry260 m profile
  · exact entry262 m profile
  · exact entry264 m profile
  · exact entry266 m profile
  · exact entry268 m profile
  · exact entry272 m profile
  · exact entry274 m profile
  · exact entry276 m profile
  · exact entry278 m profile
  · exact entry280 m profile
  · exact entry282 m profile
  · exact entry284 m profile
  · exact entry286 m profile
  · exact entry288 m profile
  · exact entry290 m profile
  · exact entry292 m profile
  · exact entry294 m profile
  · exact entry296 m profile
  · exact entry298 m profile
  · exact entry300 m profile
  · exact entry302 m profile

end Discv5.IDSign.RISCV64.Linux
