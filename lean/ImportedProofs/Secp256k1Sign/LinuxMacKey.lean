import ImportedProofs.Secp256k1Sign.LinuxMacDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

user_mac16 key 0 (0x7159#16)
user_mac16 key 2 (0xe006#16)
user_mac16 key 4 (0xe422#16)
user_mac16 key 6 (0xe826#16)
user_mac16 key 8 (0xec4a#16)
user_mac16 key 10 (0xf04e#16)
user_mac16 key 12 (0xf452#16)
user_mac16 key 14 (0xf856#16)
user_mac16 key 16 (0xfc5a#16)
user_mac16 key 18 (0xe0de#16)
user_mac16 key 20 (0xe4e2#16)
user_mac16 key 22 (0xe8e6#16)
user_mac16 key 24 (0xecea#16)
user_mac16 key 26 (0xf0ee#16)
user_mac16 key 28 (0x84aa#16)
user_mac16 key 30 (0x892e#16)
user_mac32 key 32 (0x93023#32)
user_mac32 key 36 (0x93423#32)
user_mac32 key 40 (0x93823#32)
user_mac32 key 44 (0x93c23#32)
user_mac32 key 48 (0x2093023#32)
user_mac16 key 50 (0x0209#16)
user_mac32 key 52 (0x2093423#32)
user_mac16 key 54 (0x0209#16)
user_mac32 key 56 (0x2093823#32)
user_mac16 key 58 (0x0209#16)
user_mac32 key 60 (0x2093c23#32)
user_mac16 key 62 (0x0209#16)
user_mac32 key 64 (0x104b303#32)
user_mac16 key 66 (0x0104#16)
user_mac32 key 68 (0x4000293#32)
user_mac16 key 70 (0x0400#16)
user_mac32 key 72 (0x262ed63#32)
user_mac16 key 74 (0x0262#16)
user_mac32 key 76 (0x84bf03#32)
user_mac16 key 78 (0x0084#16)
user_mac16 key 80 (0x9f26#16)
user_mac16 key 82 (0x8eca#16)
user_mac16 key 84 (0x4fa1#16)
user_mac32 key 86 (0x1f36a63#32)
user_mac32 key 90 (0xf3f83#32)
user_mac32 key 94 (0x1feb023#32)
user_mac16 key 96 (0x01fe#16)
user_mac16 key 98 (0xf21#16)
user_mac16 key 100 (0xea1#16)
user_mac16 key 102 (0x1361#16)
user_mac16 key 104 (0xb7f5#16)
user_mac32 key 106 (0x30a63#32)
user_mac32 key 110 (0xf4f83#32)
user_mac32 key 114 (0x1fe8023#32)
user_mac16 key 116 (0x01fe#16)
user_mac16 key 118 (0xf05#16)
user_mac16 key 120 (0xe85#16)
user_mac16 key 122 (0x137d#16)
user_mac16 key 124 (0xb7fd#16)
user_mac16 key 126 (0x4501#16)
user_mac16 key 128 (0xa029#16)
user_mac16 key 130 (0x8526#16)
user_mac16 key 132 (0x85ca#16)
user_mac32 key 134 (0x8eaff0ef#32)
user_mac16 key 138 (0x6082#16)
user_mac16 key 140 (0x6422#16)
user_mac16 key 142 (0x64c2#16)
user_mac16 key 144 (0x6962#16)
user_mac16 key 146 (0x7982#16)
user_mac16 key 148 (0x7a22#16)
user_mac16 key 150 (0x7ac2#16)
user_mac16 key 152 (0x7b62#16)
user_mac16 key 154 (0x6b86#16)
user_mac16 key 156 (0x6c26#16)
user_mac16 key 158 (0x6cc6#16)
user_mac16 key 160 (0x6d66#16)
user_mac16 key 162 (0x7d86#16)
user_mac16 key 164 (0x6165#16)
user_mac16 key 166 (0x8082#16)

def keySites : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 90, 94, 96, 98, 100, 102, 104, 106, 110, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166]

theorem key_decoded (m : RegisterMachine) (profile : UserDecodeProfile m)
    (off : Nat) (h : off ∈ acceptedOffsets key) : HMACImageDecodeAt key m off := by
  have all : (acceptedOffsets key).all keySites.contains = true := by decide +kernel
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp all _ h)
  simp only [keySites,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key0 m profile
  · exact key2 m profile
  · exact key4 m profile
  · exact key6 m profile
  · exact key8 m profile
  · exact key10 m profile
  · exact key12 m profile
  · exact key14 m profile
  · exact key16 m profile
  · exact key18 m profile
  · exact key20 m profile
  · exact key22 m profile
  · exact key24 m profile
  · exact key26 m profile
  · exact key28 m profile
  · exact key30 m profile
  · exact key32 m profile
  · exact key36 m profile
  · exact key40 m profile
  · exact key44 m profile
  · exact key48 m profile
  · exact key50 m profile
  · exact key52 m profile
  · exact key54 m profile
  · exact key56 m profile
  · exact key58 m profile
  · exact key60 m profile
  · exact key62 m profile
  · exact key64 m profile
  · exact key66 m profile
  · exact key68 m profile
  · exact key70 m profile
  · exact key72 m profile
  · exact key74 m profile
  · exact key76 m profile
  · exact key78 m profile
  · exact key80 m profile
  · exact key82 m profile
  · exact key84 m profile
  · exact key86 m profile
  · exact key90 m profile
  · exact key94 m profile
  · exact key96 m profile
  · exact key98 m profile
  · exact key100 m profile
  · exact key102 m profile
  · exact key104 m profile
  · exact key106 m profile
  · exact key110 m profile
  · exact key114 m profile
  · exact key116 m profile
  · exact key118 m profile
  · exact key120 m profile
  · exact key122 m profile
  · exact key124 m profile
  · exact key126 m profile
  · exact key128 m profile
  · exact key130 m profile
  · exact key132 m profile
  · exact key134 m profile
  · exact key138 m profile
  · exact key140 m profile
  · exact key142 m profile
  · exact key144 m profile
  · exact key146 m profile
  · exact key148 m profile
  · exact key150 m profile
  · exact key152 m profile
  · exact key154 m profile
  · exact key156 m profile
  · exact key158 m profile
  · exact key160 m profile
  · exact key162 m profile
  · exact key164 m profile
  · exact key166 m profile

end Discv5.IDSign.RISCV64.Linux
