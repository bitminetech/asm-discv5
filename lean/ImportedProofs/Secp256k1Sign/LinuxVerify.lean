import ImportedProofs.Secp256k1Sign.LinuxBody
import Proofs.Secp256k1Verify.RISCVCallCode

namespace Discv5.IDSign.RISCV64.Linux.Verify
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev chunks := (Crypto.Secp256k1.Verify.RISCV64.program 0).bytes ()
private abbrev decoder := (Crypto.Secp256k1.Verify.RISCV64.program 0).decoder ()

curve_site32 site0 chunks decoder 0 (0xc5010113#32)
curve_site32 site1 chunks decoder 1 (0x34113023#32)
curve_site32 site2 chunks decoder 2 (0x34813423#32)
curve_site32 site3 chunks decoder 3 (0x34913823#32)
curve_site32 site4 chunks decoder 4 (0x35213c23#32)
curve_site32 site5 chunks decoder 5 (0x37313023#32)
curve_site32 site6 chunks decoder 6 (0x37413423#32)
curve_site32 site7 chunks decoder 7 (0x37513823#32)
curve_site32 site8 chunks decoder 8 (0x37613c23#32)
curve_site32 site9 chunks decoder 9 (0x39713023#32)
curve_site32 site10 chunks decoder 10 (0x39813423#32)
curve_site32 site11 chunks decoder 11 (0x39913823#32)
curve_site32 site12 chunks decoder 12 (0x39a13c23#32)
curve_site32 site13 chunks decoder 13 (0x3bb13023#32)
curve_site16 site14 chunks decoder 14 (0x84aa#16)
curve_site16 site15 chunks decoder 15 (0x892e#16)
curve_site16 site16 chunks decoder 16 (0x89b2#16)
curve_site16 site17 chunks decoder 17 (0x8a36#16)
curve_site32 site18 chunks decoder 18 (0x00001c97#32)
curve_site32 site19 chunks decoder 19 (0x7e0c8c93#32)
curve_site16 site20 chunks decoder 20 (0x858a#16)
curve_site16 site21 chunks decoder 21 (0x8526#16)
curve_site32 site22 chunks decoder 22 (0x704000ef#32)
curve_site32 site23 chunks decoder 23 (0x6c051263#32)
curve_site16 site24 chunks decoder 24 (0x4a81#16)
curve_site32 site25 chunks decoder 25 (0x0009c883#32)
curve_site16 site26 chunks decoder 26 (0x08a2#16)
curve_site32 site27 chunks decoder 27 (0x0019cf83#32)
curve_site32 site28 chunks decoder 28 (0x01f8e8b3#32)
curve_site16 site29 chunks decoder 29 (0x08a2#16)
curve_site32 site30 chunks decoder 30 (0x0029cf83#32)
curve_site32 site31 chunks decoder 31 (0x01f8e8b3#32)
curve_site16 site32 chunks decoder 32 (0x08a2#16)
curve_site32 site33 chunks decoder 33 (0x0039cf83#32)
curve_site32 site34 chunks decoder 34 (0x01f8e8b3#32)
curve_site16 site35 chunks decoder 35 (0x08a2#16)
curve_site32 site36 chunks decoder 36 (0x0049cf83#32)
curve_site32 site37 chunks decoder 37 (0x01f8e8b3#32)
curve_site16 site38 chunks decoder 38 (0x08a2#16)
curve_site32 site39 chunks decoder 39 (0x0059cf83#32)
curve_site32 site40 chunks decoder 40 (0x01f8e8b3#32)
curve_site16 site41 chunks decoder 41 (0x08a2#16)
curve_site32 site42 chunks decoder 42 (0x0069cf83#32)
curve_site32 site43 chunks decoder 43 (0x01f8e8b3#32)
curve_site16 site44 chunks decoder 44 (0x08a2#16)
curve_site32 site45 chunks decoder 45 (0x0079cf83#32)
curve_site32 site46 chunks decoder 46 (0x01f8e8b3#32)
curve_site32 site47 chunks decoder 47 (0x0089c803#32)

private def sites0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem part0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites0) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site24 m profile
  · exact site25 m profile
  · exact site26 m profile
  · exact site27 m profile
  · exact site28 m profile
  · exact site29 m profile
  · exact site30 m profile
  · exact site31 m profile
  · exact site32 m profile
  · exact site33 m profile
  · exact site34 m profile
  · exact site35 m profile
  · exact site36 m profile
  · exact site37 m profile
  · exact site38 m profile
  · exact site39 m profile
  · exact site40 m profile
  · exact site41 m profile
  · exact site42 m profile
  · exact site43 m profile
  · exact site44 m profile
  · exact site45 m profile
  · exact site46 m profile
  · exact site47 m profile

curve_site16 site48 chunks decoder 48 (0x0822#16)
curve_site32 site49 chunks decoder 49 (0x0099cf83#32)
curve_site32 site50 chunks decoder 50 (0x01f86833#32)
curve_site16 site51 chunks decoder 51 (0x0822#16)
curve_site32 site52 chunks decoder 52 (0x00a9cf83#32)
curve_site32 site53 chunks decoder 53 (0x01f86833#32)
curve_site16 site54 chunks decoder 54 (0x0822#16)
curve_site32 site55 chunks decoder 55 (0x00b9cf83#32)
curve_site32 site56 chunks decoder 56 (0x01f86833#32)
curve_site16 site57 chunks decoder 57 (0x0822#16)
curve_site32 site58 chunks decoder 58 (0x00c9cf83#32)
curve_site32 site59 chunks decoder 59 (0x01f86833#32)
curve_site16 site60 chunks decoder 60 (0x0822#16)
curve_site32 site61 chunks decoder 61 (0x00d9cf83#32)
curve_site32 site62 chunks decoder 62 (0x01f86833#32)
curve_site16 site63 chunks decoder 63 (0x0822#16)
curve_site32 site64 chunks decoder 64 (0x00e9cf83#32)
curve_site32 site65 chunks decoder 65 (0x01f86833#32)
curve_site16 site66 chunks decoder 66 (0x0822#16)
curve_site32 site67 chunks decoder 67 (0x00f9cf83#32)
curve_site32 site68 chunks decoder 68 (0x01f86833#32)
curve_site32 site69 chunks decoder 69 (0x0109c783#32)
curve_site16 site70 chunks decoder 70 (0x07a2#16)
curve_site32 site71 chunks decoder 71 (0x0119cf83#32)
curve_site32 site72 chunks decoder 72 (0x01f7e7b3#32)
curve_site16 site73 chunks decoder 73 (0x07a2#16)
curve_site32 site74 chunks decoder 74 (0x0129cf83#32)
curve_site32 site75 chunks decoder 75 (0x01f7e7b3#32)
curve_site16 site76 chunks decoder 76 (0x07a2#16)
curve_site32 site77 chunks decoder 77 (0x0139cf83#32)
curve_site32 site78 chunks decoder 78 (0x01f7e7b3#32)
curve_site16 site79 chunks decoder 79 (0x07a2#16)
curve_site32 site80 chunks decoder 80 (0x0149cf83#32)
curve_site32 site81 chunks decoder 81 (0x01f7e7b3#32)
curve_site16 site82 chunks decoder 82 (0x07a2#16)
curve_site32 site83 chunks decoder 83 (0x0159cf83#32)
curve_site32 site84 chunks decoder 84 (0x01f7e7b3#32)
curve_site16 site85 chunks decoder 85 (0x07a2#16)
curve_site32 site86 chunks decoder 86 (0x0169cf83#32)
curve_site32 site87 chunks decoder 87 (0x01f7e7b3#32)
curve_site16 site88 chunks decoder 88 (0x07a2#16)
curve_site32 site89 chunks decoder 89 (0x0179cf83#32)
curve_site32 site90 chunks decoder 90 (0x01f7e7b3#32)
curve_site32 site91 chunks decoder 91 (0x0189c703#32)
curve_site16 site92 chunks decoder 92 (0x0722#16)
curve_site32 site93 chunks decoder 93 (0x0199cf83#32)
curve_site32 site94 chunks decoder 94 (0x01f76733#32)
curve_site16 site95 chunks decoder 95 (0x0722#16)

private def sites1 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

private theorem part1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites1) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site48 m profile
  · exact site49 m profile
  · exact site50 m profile
  · exact site51 m profile
  · exact site52 m profile
  · exact site53 m profile
  · exact site54 m profile
  · exact site55 m profile
  · exact site56 m profile
  · exact site57 m profile
  · exact site58 m profile
  · exact site59 m profile
  · exact site60 m profile
  · exact site61 m profile
  · exact site62 m profile
  · exact site63 m profile
  · exact site64 m profile
  · exact site65 m profile
  · exact site66 m profile
  · exact site67 m profile
  · exact site68 m profile
  · exact site69 m profile
  · exact site70 m profile
  · exact site71 m profile
  · exact site72 m profile
  · exact site73 m profile
  · exact site74 m profile
  · exact site75 m profile
  · exact site76 m profile
  · exact site77 m profile
  · exact site78 m profile
  · exact site79 m profile
  · exact site80 m profile
  · exact site81 m profile
  · exact site82 m profile
  · exact site83 m profile
  · exact site84 m profile
  · exact site85 m profile
  · exact site86 m profile
  · exact site87 m profile
  · exact site88 m profile
  · exact site89 m profile
  · exact site90 m profile
  · exact site91 m profile
  · exact site92 m profile
  · exact site93 m profile
  · exact site94 m profile
  · exact site95 m profile

curve_site32 site96 chunks decoder 96 (0x01a9cf83#32)
curve_site32 site97 chunks decoder 97 (0x01f76733#32)
curve_site16 site98 chunks decoder 98 (0x0722#16)
curve_site32 site99 chunks decoder 99 (0x01b9cf83#32)
curve_site32 site100 chunks decoder 100 (0x01f76733#32)
curve_site16 site101 chunks decoder 101 (0x0722#16)
curve_site32 site102 chunks decoder 102 (0x01c9cf83#32)
curve_site32 site103 chunks decoder 103 (0x01f76733#32)
curve_site16 site104 chunks decoder 104 (0x0722#16)
curve_site32 site105 chunks decoder 105 (0x01d9cf83#32)
curve_site32 site106 chunks decoder 106 (0x01f76733#32)
curve_site16 site107 chunks decoder 107 (0x0722#16)
curve_site32 site108 chunks decoder 108 (0x01e9cf83#32)
curve_site32 site109 chunks decoder 109 (0x01f76733#32)
curve_site16 site110 chunks decoder 110 (0x0722#16)
curve_site32 site111 chunks decoder 111 (0x01f9cf83#32)
curve_site32 site112 chunks decoder 112 (0x01f76733#32)
curve_site32 site113 chunks decoder 113 (0x00f762b3#32)
curve_site32 site114 chunks decoder 114 (0x0102e2b3#32)
curve_site32 site115 chunks decoder 115 (0x0112e2b3#32)
curve_site32 site116 chunks decoder 116 (0x58028263#32)
curve_site32 site117 chunks decoder 117 (0x000cb303#32)
curve_site32 site118 chunks decoder 118 (0x006732b3#32)
curve_site32 site119 chunks decoder 119 (0x008cb303#32)
curve_site32 site120 chunks decoder 120 (0x0067b3b3#32)
curve_site32 site121 chunks decoder 121 (0x40678e33#32)
curve_site32 site122 chunks decoder 122 (0x005e3e33#32)
curve_site32 site123 chunks decoder 123 (0x01c3e2b3#32)
curve_site32 site124 chunks decoder 124 (0x010cb303#32)
curve_site32 site125 chunks decoder 125 (0x006833b3#32)
curve_site32 site126 chunks decoder 126 (0x40680e33#32)
curve_site32 site127 chunks decoder 127 (0x005e3e33#32)
curve_site32 site128 chunks decoder 128 (0x01c3e2b3#32)
curve_site32 site129 chunks decoder 129 (0x018cb303#32)
curve_site32 site130 chunks decoder 130 (0x0068b3b3#32)
curve_site32 site131 chunks decoder 131 (0x40688e33#32)
curve_site32 site132 chunks decoder 132 (0x005e3e33#32)
curve_site32 site133 chunks decoder 133 (0x01c3e2b3#32)
curve_site32 site134 chunks decoder 134 (0x52028e63#32)
curve_site32 site135 chunks decoder 135 (0x22e13023#32)
curve_site32 site136 chunks decoder 136 (0x22f13423#32)
curve_site32 site137 chunks decoder 137 (0x23013823#32)
curve_site32 site138 chunks decoder 138 (0x23113c23#32)
curve_site32 site139 chunks decoder 139 (0x0209c883#32)
curve_site16 site140 chunks decoder 140 (0x08a2#16)
curve_site32 site141 chunks decoder 141 (0x0219cf83#32)
curve_site32 site142 chunks decoder 142 (0x01f8e8b3#32)
curve_site16 site143 chunks decoder 143 (0x08a2#16)

private def sites2 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]

private theorem part2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites2) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site96 m profile
  · exact site97 m profile
  · exact site98 m profile
  · exact site99 m profile
  · exact site100 m profile
  · exact site101 m profile
  · exact site102 m profile
  · exact site103 m profile
  · exact site104 m profile
  · exact site105 m profile
  · exact site106 m profile
  · exact site107 m profile
  · exact site108 m profile
  · exact site109 m profile
  · exact site110 m profile
  · exact site111 m profile
  · exact site112 m profile
  · exact site113 m profile
  · exact site114 m profile
  · exact site115 m profile
  · exact site116 m profile
  · exact site117 m profile
  · exact site118 m profile
  · exact site119 m profile
  · exact site120 m profile
  · exact site121 m profile
  · exact site122 m profile
  · exact site123 m profile
  · exact site124 m profile
  · exact site125 m profile
  · exact site126 m profile
  · exact site127 m profile
  · exact site128 m profile
  · exact site129 m profile
  · exact site130 m profile
  · exact site131 m profile
  · exact site132 m profile
  · exact site133 m profile
  · exact site134 m profile
  · exact site135 m profile
  · exact site136 m profile
  · exact site137 m profile
  · exact site138 m profile
  · exact site139 m profile
  · exact site140 m profile
  · exact site141 m profile
  · exact site142 m profile
  · exact site143 m profile

curve_site32 site144 chunks decoder 144 (0x0229cf83#32)
curve_site32 site145 chunks decoder 145 (0x01f8e8b3#32)
curve_site16 site146 chunks decoder 146 (0x08a2#16)
curve_site32 site147 chunks decoder 147 (0x0239cf83#32)
curve_site32 site148 chunks decoder 148 (0x01f8e8b3#32)
curve_site16 site149 chunks decoder 149 (0x08a2#16)
curve_site32 site150 chunks decoder 150 (0x0249cf83#32)
curve_site32 site151 chunks decoder 151 (0x01f8e8b3#32)
curve_site16 site152 chunks decoder 152 (0x08a2#16)
curve_site32 site153 chunks decoder 153 (0x0259cf83#32)
curve_site32 site154 chunks decoder 154 (0x01f8e8b3#32)
curve_site16 site155 chunks decoder 155 (0x08a2#16)
curve_site32 site156 chunks decoder 156 (0x0269cf83#32)
curve_site32 site157 chunks decoder 157 (0x01f8e8b3#32)
curve_site16 site158 chunks decoder 158 (0x08a2#16)
curve_site32 site159 chunks decoder 159 (0x0279cf83#32)
curve_site32 site160 chunks decoder 160 (0x01f8e8b3#32)
curve_site32 site161 chunks decoder 161 (0x0289c803#32)
curve_site16 site162 chunks decoder 162 (0x0822#16)
curve_site32 site163 chunks decoder 163 (0x0299cf83#32)
curve_site32 site164 chunks decoder 164 (0x01f86833#32)
curve_site16 site165 chunks decoder 165 (0x0822#16)
curve_site32 site166 chunks decoder 166 (0x02a9cf83#32)
curve_site32 site167 chunks decoder 167 (0x01f86833#32)
curve_site16 site168 chunks decoder 168 (0x0822#16)
curve_site32 site169 chunks decoder 169 (0x02b9cf83#32)
curve_site32 site170 chunks decoder 170 (0x01f86833#32)
curve_site16 site171 chunks decoder 171 (0x0822#16)
curve_site32 site172 chunks decoder 172 (0x02c9cf83#32)
curve_site32 site173 chunks decoder 173 (0x01f86833#32)
curve_site16 site174 chunks decoder 174 (0x0822#16)
curve_site32 site175 chunks decoder 175 (0x02d9cf83#32)
curve_site32 site176 chunks decoder 176 (0x01f86833#32)
curve_site16 site177 chunks decoder 177 (0x0822#16)
curve_site32 site178 chunks decoder 178 (0x02e9cf83#32)
curve_site32 site179 chunks decoder 179 (0x01f86833#32)
curve_site16 site180 chunks decoder 180 (0x0822#16)
curve_site32 site181 chunks decoder 181 (0x02f9cf83#32)
curve_site32 site182 chunks decoder 182 (0x01f86833#32)
curve_site32 site183 chunks decoder 183 (0x0309c783#32)
curve_site16 site184 chunks decoder 184 (0x07a2#16)
curve_site32 site185 chunks decoder 185 (0x0319cf83#32)
curve_site32 site186 chunks decoder 186 (0x01f7e7b3#32)
curve_site16 site187 chunks decoder 187 (0x07a2#16)
curve_site32 site188 chunks decoder 188 (0x0329cf83#32)
curve_site32 site189 chunks decoder 189 (0x01f7e7b3#32)
curve_site16 site190 chunks decoder 190 (0x07a2#16)
curve_site32 site191 chunks decoder 191 (0x0339cf83#32)

private def sites3 : List Nat := [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]

private theorem part3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites3) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site168 m profile
  · exact site169 m profile
  · exact site170 m profile
  · exact site171 m profile
  · exact site172 m profile
  · exact site173 m profile
  · exact site174 m profile
  · exact site175 m profile
  · exact site176 m profile
  · exact site177 m profile
  · exact site178 m profile
  · exact site179 m profile
  · exact site180 m profile
  · exact site181 m profile
  · exact site182 m profile
  · exact site183 m profile
  · exact site184 m profile
  · exact site185 m profile
  · exact site186 m profile
  · exact site187 m profile
  · exact site188 m profile
  · exact site189 m profile
  · exact site190 m profile
  · exact site191 m profile

curve_site32 site192 chunks decoder 192 (0x01f7e7b3#32)
curve_site16 site193 chunks decoder 193 (0x07a2#16)
curve_site32 site194 chunks decoder 194 (0x0349cf83#32)
curve_site32 site195 chunks decoder 195 (0x01f7e7b3#32)
curve_site16 site196 chunks decoder 196 (0x07a2#16)
curve_site32 site197 chunks decoder 197 (0x0359cf83#32)
curve_site32 site198 chunks decoder 198 (0x01f7e7b3#32)
curve_site16 site199 chunks decoder 199 (0x07a2#16)
curve_site32 site200 chunks decoder 200 (0x0369cf83#32)
curve_site32 site201 chunks decoder 201 (0x01f7e7b3#32)
curve_site16 site202 chunks decoder 202 (0x07a2#16)
curve_site32 site203 chunks decoder 203 (0x0379cf83#32)
curve_site32 site204 chunks decoder 204 (0x01f7e7b3#32)
curve_site32 site205 chunks decoder 205 (0x0389c703#32)
curve_site16 site206 chunks decoder 206 (0x0722#16)
curve_site32 site207 chunks decoder 207 (0x0399cf83#32)
curve_site32 site208 chunks decoder 208 (0x01f76733#32)
curve_site16 site209 chunks decoder 209 (0x0722#16)
curve_site32 site210 chunks decoder 210 (0x03a9cf83#32)
curve_site32 site211 chunks decoder 211 (0x01f76733#32)
curve_site16 site212 chunks decoder 212 (0x0722#16)
curve_site32 site213 chunks decoder 213 (0x03b9cf83#32)
curve_site32 site214 chunks decoder 214 (0x01f76733#32)
curve_site16 site215 chunks decoder 215 (0x0722#16)
curve_site32 site216 chunks decoder 216 (0x03c9cf83#32)
curve_site32 site217 chunks decoder 217 (0x01f76733#32)
curve_site16 site218 chunks decoder 218 (0x0722#16)
curve_site32 site219 chunks decoder 219 (0x03d9cf83#32)
curve_site32 site220 chunks decoder 220 (0x01f76733#32)
curve_site16 site221 chunks decoder 221 (0x0722#16)
curve_site32 site222 chunks decoder 222 (0x03e9cf83#32)
curve_site32 site223 chunks decoder 223 (0x01f76733#32)
curve_site16 site224 chunks decoder 224 (0x0722#16)
curve_site32 site225 chunks decoder 225 (0x03f9cf83#32)
curve_site32 site226 chunks decoder 226 (0x01f76733#32)
curve_site32 site227 chunks decoder 227 (0x00f762b3#32)
curve_site32 site228 chunks decoder 228 (0x0102e2b3#32)
curve_site32 site229 chunks decoder 229 (0x0112e2b3#32)
curve_site32 site230 chunks decoder 230 (0x3e028a63#32)
curve_site32 site231 chunks decoder 231 (0x00001f17#32)
curve_site32 site232 chunks decoder 232 (0x64af0f13#32)
curve_site32 site233 chunks decoder 233 (0x000f3303#32)
curve_site32 site234 chunks decoder 234 (0x00e332b3#32)
curve_site32 site235 chunks decoder 235 (0x008f3303#32)
curve_site32 site236 chunks decoder 236 (0x00f333b3#32)
curve_site32 site237 chunks decoder 237 (0x40f30e33#32)
curve_site32 site238 chunks decoder 238 (0x005e3e33#32)
curve_site32 site239 chunks decoder 239 (0x01c3e2b3#32)

private def sites4 : List Nat := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]

private theorem part4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites4) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site192 m profile
  · exact site193 m profile
  · exact site194 m profile
  · exact site195 m profile
  · exact site196 m profile
  · exact site197 m profile
  · exact site198 m profile
  · exact site199 m profile
  · exact site200 m profile
  · exact site201 m profile
  · exact site202 m profile
  · exact site203 m profile
  · exact site204 m profile
  · exact site205 m profile
  · exact site206 m profile
  · exact site207 m profile
  · exact site208 m profile
  · exact site209 m profile
  · exact site210 m profile
  · exact site211 m profile
  · exact site212 m profile
  · exact site213 m profile
  · exact site214 m profile
  · exact site215 m profile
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

curve_site32 site240 chunks decoder 240 (0x010f3303#32)
curve_site32 site241 chunks decoder 241 (0x010333b3#32)
curve_site32 site242 chunks decoder 242 (0x41030e33#32)
curve_site32 site243 chunks decoder 243 (0x005e3e33#32)
curve_site32 site244 chunks decoder 244 (0x01c3e2b3#32)
curve_site32 site245 chunks decoder 245 (0x018f3303#32)
curve_site32 site246 chunks decoder 246 (0x011333b3#32)
curve_site32 site247 chunks decoder 247 (0x41130e33#32)
curve_site32 site248 chunks decoder 248 (0x005e3e33#32)
curve_site32 site249 chunks decoder 249 (0x01c3e2b3#32)
curve_site32 site250 chunks decoder 250 (0x3a029263#32)
curve_site32 site251 chunks decoder 251 (0x24e13023#32)
curve_site32 site252 chunks decoder 252 (0x24f13423#32)
curve_site32 site253 chunks decoder 253 (0x25013823#32)
curve_site32 site254 chunks decoder 254 (0x25113c23#32)
curve_site32 site255 chunks decoder 255 (0x00094883#32)
curve_site16 site256 chunks decoder 256 (0x08a2#16)
curve_site32 site257 chunks decoder 257 (0x00194f83#32)
curve_site32 site258 chunks decoder 258 (0x01f8e8b3#32)
curve_site16 site259 chunks decoder 259 (0x08a2#16)
curve_site32 site260 chunks decoder 260 (0x00294f83#32)
curve_site32 site261 chunks decoder 261 (0x01f8e8b3#32)
curve_site16 site262 chunks decoder 262 (0x08a2#16)
curve_site32 site263 chunks decoder 263 (0x00394f83#32)
curve_site32 site264 chunks decoder 264 (0x01f8e8b3#32)
curve_site16 site265 chunks decoder 265 (0x08a2#16)
curve_site32 site266 chunks decoder 266 (0x00494f83#32)
curve_site32 site267 chunks decoder 267 (0x01f8e8b3#32)
curve_site16 site268 chunks decoder 268 (0x08a2#16)
curve_site32 site269 chunks decoder 269 (0x00594f83#32)
curve_site32 site270 chunks decoder 270 (0x01f8e8b3#32)
curve_site16 site271 chunks decoder 271 (0x08a2#16)
curve_site32 site272 chunks decoder 272 (0x00694f83#32)
curve_site32 site273 chunks decoder 273 (0x01f8e8b3#32)
curve_site16 site274 chunks decoder 274 (0x08a2#16)
curve_site32 site275 chunks decoder 275 (0x00794f83#32)
curve_site32 site276 chunks decoder 276 (0x01f8e8b3#32)
curve_site32 site277 chunks decoder 277 (0x00894803#32)
curve_site16 site278 chunks decoder 278 (0x0822#16)
curve_site32 site279 chunks decoder 279 (0x00994f83#32)
curve_site32 site280 chunks decoder 280 (0x01f86833#32)
curve_site16 site281 chunks decoder 281 (0x0822#16)
curve_site32 site282 chunks decoder 282 (0x00a94f83#32)
curve_site32 site283 chunks decoder 283 (0x01f86833#32)
curve_site16 site284 chunks decoder 284 (0x0822#16)
curve_site32 site285 chunks decoder 285 (0x00b94f83#32)
curve_site32 site286 chunks decoder 286 (0x01f86833#32)
curve_site16 site287 chunks decoder 287 (0x0822#16)

private def sites5 : List Nat := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287]

private theorem part5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites5) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site264 m profile
  · exact site265 m profile
  · exact site266 m profile
  · exact site267 m profile
  · exact site268 m profile
  · exact site269 m profile
  · exact site270 m profile
  · exact site271 m profile
  · exact site272 m profile
  · exact site273 m profile
  · exact site274 m profile
  · exact site275 m profile
  · exact site276 m profile
  · exact site277 m profile
  · exact site278 m profile
  · exact site279 m profile
  · exact site280 m profile
  · exact site281 m profile
  · exact site282 m profile
  · exact site283 m profile
  · exact site284 m profile
  · exact site285 m profile
  · exact site286 m profile
  · exact site287 m profile

curve_site32 site288 chunks decoder 288 (0x00c94f83#32)
curve_site32 site289 chunks decoder 289 (0x01f86833#32)
curve_site16 site290 chunks decoder 290 (0x0822#16)
curve_site32 site291 chunks decoder 291 (0x00d94f83#32)
curve_site32 site292 chunks decoder 292 (0x01f86833#32)
curve_site16 site293 chunks decoder 293 (0x0822#16)
curve_site32 site294 chunks decoder 294 (0x00e94f83#32)
curve_site32 site295 chunks decoder 295 (0x01f86833#32)
curve_site16 site296 chunks decoder 296 (0x0822#16)
curve_site32 site297 chunks decoder 297 (0x00f94f83#32)
curve_site32 site298 chunks decoder 298 (0x01f86833#32)
curve_site32 site299 chunks decoder 299 (0x01094783#32)
curve_site16 site300 chunks decoder 300 (0x07a2#16)
curve_site32 site301 chunks decoder 301 (0x01194f83#32)
curve_site32 site302 chunks decoder 302 (0x01f7e7b3#32)
curve_site16 site303 chunks decoder 303 (0x07a2#16)
curve_site32 site304 chunks decoder 304 (0x01294f83#32)
curve_site32 site305 chunks decoder 305 (0x01f7e7b3#32)
curve_site16 site306 chunks decoder 306 (0x07a2#16)
curve_site32 site307 chunks decoder 307 (0x01394f83#32)
curve_site32 site308 chunks decoder 308 (0x01f7e7b3#32)
curve_site16 site309 chunks decoder 309 (0x07a2#16)
curve_site32 site310 chunks decoder 310 (0x01494f83#32)
curve_site32 site311 chunks decoder 311 (0x01f7e7b3#32)
curve_site16 site312 chunks decoder 312 (0x07a2#16)
curve_site32 site313 chunks decoder 313 (0x01594f83#32)
curve_site32 site314 chunks decoder 314 (0x01f7e7b3#32)
curve_site16 site315 chunks decoder 315 (0x07a2#16)
curve_site32 site316 chunks decoder 316 (0x01694f83#32)
curve_site32 site317 chunks decoder 317 (0x01f7e7b3#32)
curve_site16 site318 chunks decoder 318 (0x07a2#16)
curve_site32 site319 chunks decoder 319 (0x01794f83#32)
curve_site32 site320 chunks decoder 320 (0x01f7e7b3#32)
curve_site32 site321 chunks decoder 321 (0x01894703#32)
curve_site16 site322 chunks decoder 322 (0x0722#16)
curve_site32 site323 chunks decoder 323 (0x01994f83#32)
curve_site32 site324 chunks decoder 324 (0x01f76733#32)
curve_site16 site325 chunks decoder 325 (0x0722#16)
curve_site32 site326 chunks decoder 326 (0x01a94f83#32)
curve_site32 site327 chunks decoder 327 (0x01f76733#32)
curve_site16 site328 chunks decoder 328 (0x0722#16)
curve_site32 site329 chunks decoder 329 (0x01b94f83#32)
curve_site32 site330 chunks decoder 330 (0x01f76733#32)
curve_site16 site331 chunks decoder 331 (0x0722#16)
curve_site32 site332 chunks decoder 332 (0x01c94f83#32)
curve_site32 site333 chunks decoder 333 (0x01f76733#32)
curve_site16 site334 chunks decoder 334 (0x0722#16)
curve_site32 site335 chunks decoder 335 (0x01d94f83#32)

private def sites6 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335]

private theorem part6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites6) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site312 m profile
  · exact site313 m profile
  · exact site314 m profile
  · exact site315 m profile
  · exact site316 m profile
  · exact site317 m profile
  · exact site318 m profile
  · exact site319 m profile
  · exact site320 m profile
  · exact site321 m profile
  · exact site322 m profile
  · exact site323 m profile
  · exact site324 m profile
  · exact site325 m profile
  · exact site326 m profile
  · exact site327 m profile
  · exact site328 m profile
  · exact site329 m profile
  · exact site330 m profile
  · exact site331 m profile
  · exact site332 m profile
  · exact site333 m profile
  · exact site334 m profile
  · exact site335 m profile

curve_site32 site336 chunks decoder 336 (0x01f76733#32)
curve_site16 site337 chunks decoder 337 (0x0722#16)
curve_site32 site338 chunks decoder 338 (0x01e94f83#32)
curve_site32 site339 chunks decoder 339 (0x01f76733#32)
curve_site16 site340 chunks decoder 340 (0x0722#16)
curve_site32 site341 chunks decoder 341 (0x01f94f83#32)
curve_site32 site342 chunks decoder 342 (0x01f76733#32)
curve_site32 site343 chunks decoder 343 (0x000cbf03#32)
curve_site32 site344 chunks decoder 344 (0x01e73eb3#32)
curve_site32 site345 chunks decoder 345 (0x41e702b3#32)
curve_site32 site346 chunks decoder 346 (0x008cbf03#32)
curve_site32 site347 chunks decoder 347 (0x01e7bfb3#32)
curve_site32 site348 chunks decoder 348 (0x41e78333#32)
curve_site32 site349 chunks decoder 349 (0x01d33f33#32)
curve_site32 site350 chunks decoder 350 (0x41d30333#32)
curve_site32 site351 chunks decoder 351 (0x01efeeb3#32)
curve_site32 site352 chunks decoder 352 (0x010cbf03#32)
curve_site32 site353 chunks decoder 353 (0x01e83fb3#32)
curve_site32 site354 chunks decoder 354 (0x41e803b3#32)
curve_site32 site355 chunks decoder 355 (0x01d3bf33#32)
curve_site32 site356 chunks decoder 356 (0x41d383b3#32)
curve_site32 site357 chunks decoder 357 (0x01efeeb3#32)
curve_site32 site358 chunks decoder 358 (0x018cbf03#32)
curve_site32 site359 chunks decoder 359 (0x01e8bfb3#32)
curve_site32 site360 chunks decoder 360 (0x41e88e33#32)
curve_site32 site361 chunks decoder 361 (0x01de3f33#32)
curve_site32 site362 chunks decoder 362 (0x41de0e33#32)
curve_site32 site363 chunks decoder 363 (0x01efeeb3#32)
curve_site16 site364 chunks decoder 364 (0x1efd#16)
curve_site32 site365 chunks decoder 365 (0x00e2cf33#32)
curve_site32 site366 chunks decoder 366 (0x01df7f33#32)
curve_site32 site367 chunks decoder 367 (0x01e74733#32)
curve_site32 site368 chunks decoder 368 (0x00f34f33#32)
curve_site32 site369 chunks decoder 369 (0x01df7f33#32)
curve_site32 site370 chunks decoder 370 (0x01e7c7b3#32)
curve_site32 site371 chunks decoder 371 (0x0103cf33#32)
curve_site32 site372 chunks decoder 372 (0x01df7f33#32)
curve_site32 site373 chunks decoder 373 (0x01e84833#32)
curve_site32 site374 chunks decoder 374 (0x011e4f33#32)
curve_site32 site375 chunks decoder 375 (0x01df7f33#32)
curve_site32 site376 chunks decoder 376 (0x01e8c8b3#32)
curve_site32 site377 chunks decoder 377 (0x26e13023#32)
curve_site32 site378 chunks decoder 378 (0x26f13423#32)
curve_site32 site379 chunks decoder 379 (0x27013823#32)
curve_site32 site380 chunks decoder 380 (0x27113c23#32)
curve_site16 site381 chunks decoder 381 (0x4285#16)
curve_site32 site382 chunks decoder 382 (0x30513023#32)
curve_site32 site383 chunks decoder 383 (0x30013423#32)

private def sites7 : List Nat := [336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]

private theorem part7 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites7) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site360 m profile
  · exact site361 m profile
  · exact site362 m profile
  · exact site363 m profile
  · exact site364 m profile
  · exact site365 m profile
  · exact site366 m profile
  · exact site367 m profile
  · exact site368 m profile
  · exact site369 m profile
  · exact site370 m profile
  · exact site371 m profile
  · exact site372 m profile
  · exact site373 m profile
  · exact site374 m profile
  · exact site375 m profile
  · exact site376 m profile
  · exact site377 m profile
  · exact site378 m profile
  · exact site379 m profile
  · exact site380 m profile
  · exact site381 m profile
  · exact site382 m profile
  · exact site383 m profile

curve_site32 site384 chunks decoder 384 (0x30013823#32)
curve_site32 site385 chunks decoder 385 (0x30013c23#32)
curve_site32 site386 chunks decoder 386 (0x048cb283#32)
curve_site32 site387 chunks decoder 387 (0x32513023#32)
curve_site32 site388 chunks decoder 388 (0x050cb283#32)
curve_site32 site389 chunks decoder 389 (0x32513423#32)
curve_site32 site390 chunks decoder 390 (0x058cb283#32)
curve_site32 site391 chunks decoder 391 (0x32513823#32)
curve_site32 site392 chunks decoder 392 (0x060cb283#32)
curve_site32 site393 chunks decoder 393 (0x32513c23#32)
curve_site32 site394 chunks decoder 394 (0x00001317#32)
curve_site32 site395 chunks decoder 395 (0x31a30313#32)
curve_site32 site396 chunks decoder 396 (0x00033283#32)
curve_site16 site397 chunks decoder 397 (0xf096#16)
curve_site32 site398 chunks decoder 398 (0x00833283#32)
curve_site16 site399 chunks decoder 399 (0xf496#16)
curve_site32 site400 chunks decoder 400 (0x01033283#32)
curve_site16 site401 chunks decoder 401 (0xf896#16)
curve_site32 site402 chunks decoder 402 (0x01833283#32)
curve_site16 site403 chunks decoder 403 (0xfc96#16)
curve_site32 site404 chunks decoder 404 (0x02033283#32)
curve_site16 site405 chunks decoder 405 (0xe116#16)
curve_site32 site406 chunks decoder 406 (0x02833283#32)
curve_site16 site407 chunks decoder 407 (0xe516#16)
curve_site32 site408 chunks decoder 408 (0x03033283#32)
curve_site16 site409 chunks decoder 409 (0xe916#16)
curve_site32 site410 chunks decoder 410 (0x03833283#32)
curve_site16 site411 chunks decoder 411 (0xed16#16)
curve_site32 site412 chunks decoder 412 (0x00001317#32)
curve_site32 site413 chunks decoder 413 (0x21230313#32)
curve_site32 site414 chunks decoder 414 (0x02833283#32)
curve_site16 site415 chunks decoder 415 (0xf116#16)
curve_site32 site416 chunks decoder 416 (0x03033283#32)
curve_site16 site417 chunks decoder 417 (0xf516#16)
curve_site32 site418 chunks decoder 418 (0x03833283#32)
curve_site16 site419 chunks decoder 419 (0xf916#16)
curve_site32 site420 chunks decoder 420 (0x04033283#32)
curve_site16 site421 chunks decoder 421 (0xfd16#16)
curve_site16 site422 chunks decoder 422 (0x0488#16)
curve_site16 site423 chunks decoder 423 (0x160c#16)
curve_site16 site424 chunks decoder 424 (0x8666#16)
curve_site16 site425 chunks decoder 425 (0x1594#16)
curve_site32 site426 chunks decoder 426 (0x3a3000ef#32)
curve_site16 site427 chunks decoder 427 (0x1588#16)
curve_site32 site428 chunks decoder 428 (0x00001597#32)
curve_site32 site429 chunks decoder 429 (0x37458593#32)
curve_site16 site430 chunks decoder 430 (0x8666#16)
curve_site16 site431 chunks decoder 431 (0x0514#16)

private def sites8 : List Nat := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431]

private theorem part8 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites8) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site408 m profile
  · exact site409 m profile
  · exact site410 m profile
  · exact site411 m profile
  · exact site412 m profile
  · exact site413 m profile
  · exact site414 m profile
  · exact site415 m profile
  · exact site416 m profile
  · exact site417 m profile
  · exact site418 m profile
  · exact site419 m profile
  · exact site420 m profile
  · exact site421 m profile
  · exact site422 m profile
  · exact site423 m profile
  · exact site424 m profile
  · exact site425 m profile
  · exact site426 m profile
  · exact site427 m profile
  · exact site428 m profile
  · exact site429 m profile
  · exact site430 m profile
  · exact site431 m profile

curve_site32 site432 chunks decoder 432 (0x2b1000ef#32)
curve_site16 site433 chunks decoder 433 (0x1488#16)
curve_site16 site434 chunks decoder 434 (0x160c#16)
curve_site16 site435 chunks decoder 435 (0x8666#16)
curve_site16 site436 chunks decoder 436 (0x1594#16)
curve_site32 site437 chunks decoder 437 (0x385000ef#32)
curve_site16 site438 chunks decoder 438 (0x1588#16)
curve_site16 site439 chunks decoder 439 (0x050c#16)
curve_site16 site440 chunks decoder 440 (0x8666#16)
curve_site16 site441 chunks decoder 441 (0x0494#16)
curve_site32 site442 chunks decoder 442 (0x379000ef#32)
curve_site16 site443 chunks decoder 443 (0x0488#16)
curve_site16 site444 chunks decoder 444 (0x060c#16)
curve_site16 site445 chunks decoder 445 (0x8666#16)
curve_site16 site446 chunks decoder 446 (0x1514#16)
curve_site32 site447 chunks decoder 447 (0x36d000ef#32)
curve_site16 site448 chunks decoder 448 (0x1408#16)
curve_site16 site449 chunks decoder 449 (0x160c#16)
curve_site16 site450 chunks decoder 450 (0x8666#16)
curve_site16 site451 chunks decoder 451 (0x1594#16)
curve_site32 site452 chunks decoder 452 (0x361000ef#32)
curve_site16 site453 chunks decoder 453 (0x1588#16)
curve_site16 site454 chunks decoder 454 (0x050c#16)
curve_site16 site455 chunks decoder 455 (0x8666#16)
curve_site16 site456 chunks decoder 456 (0x0494#16)
curve_site32 site457 chunks decoder 457 (0x355000ef#32)
curve_site16 site458 chunks decoder 458 (0x0488#16)
curve_site16 site459 chunks decoder 459 (0x060c#16)
curve_site16 site460 chunks decoder 460 (0x8666#16)
curve_site16 site461 chunks decoder 461 (0x0594#16)
curve_site32 site462 chunks decoder 462 (0x349000ef#32)
curve_site16 site463 chunks decoder 463 (0x0190#16)
curve_site16 site464 chunks decoder 464 (0x150c#16)
curve_site16 site465 chunks decoder 465 (0x1088#16)
curve_site32 site466 chunks decoder 466 (0x3ee000ef#32)
curve_site16 site467 chunks decoder 467 (0x1210#16)
curve_site16 site468 chunks decoder 468 (0x058c#16)
curve_site16 site469 chunks decoder 469 (0x850a#16)
curve_site32 site470 chunks decoder 470 (0x3e4000ef#32)
curve_site16 site471 chunks decoder 471 (0x0188#16)
curve_site16 site472 chunks decoder 472 (0x120c#16)
curve_site16 site473 chunks decoder 473 (0x0310#16)
curve_site32 site474 chunks decoder 474 (0x53a000ef#32)
curve_site16 site475 chunks decoder 475 (0x0308#16)
curve_site16 site476 chunks decoder 476 (0x138c#16)
curve_site32 site477 chunks decoder 477 (0x1c3000ef#32)
curve_site16 site478 chunks decoder 478 (0x771e#16)
curve_site16 site479 chunks decoder 479 (0x77be#16)

private def sites9 : List Nat := [432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479]

private theorem part9 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites9) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site432 m profile
  · exact site433 m profile
  · exact site434 m profile
  · exact site435 m profile
  · exact site436 m profile
  · exact site437 m profile
  · exact site438 m profile
  · exact site439 m profile
  · exact site440 m profile
  · exact site441 m profile
  · exact site442 m profile
  · exact site443 m profile
  · exact site444 m profile
  · exact site445 m profile
  · exact site446 m profile
  · exact site447 m profile
  · exact site448 m profile
  · exact site449 m profile
  · exact site450 m profile
  · exact site451 m profile
  · exact site452 m profile
  · exact site453 m profile
  · exact site454 m profile
  · exact site455 m profile
  · exact site456 m profile
  · exact site457 m profile
  · exact site458 m profile
  · exact site459 m profile
  · exact site460 m profile
  · exact site461 m profile
  · exact site462 m profile
  · exact site463 m profile
  · exact site464 m profile
  · exact site465 m profile
  · exact site466 m profile
  · exact site467 m profile
  · exact site468 m profile
  · exact site469 m profile
  · exact site470 m profile
  · exact site471 m profile
  · exact site472 m profile
  · exact site473 m profile
  · exact site474 m profile
  · exact site475 m profile
  · exact site476 m profile
  · exact site477 m profile
  · exact site478 m profile
  · exact site479 m profile

curve_site16 site480 chunks decoder 480 (0x785e#16)
curve_site16 site481 chunks decoder 481 (0x78fe#16)
curve_site32 site482 chunks decoder 482 (0x000cbf03#32)
curve_site32 site483 chunks decoder 483 (0x01e73eb3#32)
curve_site32 site484 chunks decoder 484 (0x41e702b3#32)
curve_site32 site485 chunks decoder 485 (0x008cbf03#32)
curve_site32 site486 chunks decoder 486 (0x01e7bfb3#32)
curve_site32 site487 chunks decoder 487 (0x41e78333#32)
curve_site32 site488 chunks decoder 488 (0x01d33f33#32)
curve_site32 site489 chunks decoder 489 (0x41d30333#32)
curve_site32 site490 chunks decoder 490 (0x01efeeb3#32)
curve_site32 site491 chunks decoder 491 (0x010cbf03#32)
curve_site32 site492 chunks decoder 492 (0x01e83fb3#32)
curve_site32 site493 chunks decoder 493 (0x41e803b3#32)
curve_site32 site494 chunks decoder 494 (0x01d3bf33#32)
curve_site32 site495 chunks decoder 495 (0x41d383b3#32)
curve_site32 site496 chunks decoder 496 (0x01efeeb3#32)
curve_site32 site497 chunks decoder 497 (0x018cbf03#32)
curve_site32 site498 chunks decoder 498 (0x01e8bfb3#32)
curve_site32 site499 chunks decoder 499 (0x41e88e33#32)
curve_site32 site500 chunks decoder 500 (0x01de3f33#32)
curve_site32 site501 chunks decoder 501 (0x41de0e33#32)
curve_site32 site502 chunks decoder 502 (0x01efeeb3#32)
curve_site16 site503 chunks decoder 503 (0x1efd#16)
curve_site32 site504 chunks decoder 504 (0x00e2cf33#32)
curve_site32 site505 chunks decoder 505 (0x01df7f33#32)
curve_site32 site506 chunks decoder 506 (0x01e74733#32)
curve_site32 site507 chunks decoder 507 (0x00f34f33#32)
curve_site32 site508 chunks decoder 508 (0x01df7f33#32)
curve_site32 site509 chunks decoder 509 (0x01e7c7b3#32)
curve_site32 site510 chunks decoder 510 (0x0103cf33#32)
curve_site32 site511 chunks decoder 511 (0x01df7f33#32)
curve_site32 site512 chunks decoder 512 (0x01e84833#32)
curve_site32 site513 chunks decoder 513 (0x011e4f33#32)
curve_site32 site514 chunks decoder 514 (0x01df7f33#32)
curve_site32 site515 chunks decoder 515 (0x01e8c8b3#32)
curve_site32 site516 chunks decoder 516 (0x22013283#32)
curve_site32 site517 chunks decoder 517 (0x00574733#32)
curve_site32 site518 chunks decoder 518 (0x22813283#32)
curve_site32 site519 chunks decoder 519 (0x0057c7b3#32)
curve_site32 site520 chunks decoder 520 (0x23013283#32)
curve_site32 site521 chunks decoder 521 (0x00584833#32)
curve_site32 site522 chunks decoder 522 (0x23813283#32)
curve_site32 site523 chunks decoder 523 (0x0058c8b3#32)
curve_site16 site524 chunks decoder 524 (0x8f5d#16)
curve_site32 site525 chunks decoder 525 (0x01186833#32)
curve_site32 site526 chunks decoder 526 (0x01076733#32)
curve_site32 site527 chunks decoder 527 (0x00173a93#32)

private def sites10 : List Nat := [480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527]

private theorem part10 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites10) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site480 m profile
  · exact site481 m profile
  · exact site482 m profile
  · exact site483 m profile
  · exact site484 m profile
  · exact site485 m profile
  · exact site486 m profile
  · exact site487 m profile
  · exact site488 m profile
  · exact site489 m profile
  · exact site490 m profile
  · exact site491 m profile
  · exact site492 m profile
  · exact site493 m profile
  · exact site494 m profile
  · exact site495 m profile
  · exact site496 m profile
  · exact site497 m profile
  · exact site498 m profile
  · exact site499 m profile
  · exact site500 m profile
  · exact site501 m profile
  · exact site502 m profile
  · exact site503 m profile
  · exact site504 m profile
  · exact site505 m profile
  · exact site506 m profile
  · exact site507 m profile
  · exact site508 m profile
  · exact site509 m profile
  · exact site510 m profile
  · exact site511 m profile
  · exact site512 m profile
  · exact site513 m profile
  · exact site514 m profile
  · exact site515 m profile
  · exact site516 m profile
  · exact site517 m profile
  · exact site518 m profile
  · exact site519 m profile
  · exact site520 m profile
  · exact site521 m profile
  · exact site522 m profile
  · exact site523 m profile
  · exact site524 m profile
  · exact site525 m profile
  · exact site526 m profile
  · exact site527 m profile

curve_site32 site528 chunks decoder 528 (0x015a3023#32)
curve_site16 site529 chunks decoder 529 (0x4501#16)
curve_site32 site530 chunks decoder 530 (0x34013083#32)
curve_site32 site531 chunks decoder 531 (0x34813403#32)
curve_site32 site532 chunks decoder 532 (0x35013483#32)
curve_site32 site533 chunks decoder 533 (0x35813903#32)
curve_site32 site534 chunks decoder 534 (0x36013983#32)
curve_site32 site535 chunks decoder 535 (0x36813a03#32)
curve_site32 site536 chunks decoder 536 (0x37013a83#32)
curve_site32 site537 chunks decoder 537 (0x37813b03#32)
curve_site32 site538 chunks decoder 538 (0x38013b83#32)
curve_site32 site539 chunks decoder 539 (0x38813c03#32)
curve_site32 site540 chunks decoder 540 (0x39013c83#32)
curve_site32 site541 chunks decoder 541 (0x39813d03#32)
curve_site32 site542 chunks decoder 542 (0x3a013d83#32)
curve_site32 site543 chunks decoder 543 (0x3b010113#32)
curve_site16 site544 chunks decoder 544 (0x8082#16)

private def sites11 : List Nat := [528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544]

private theorem part11 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites11) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site528 m profile
  · exact site529 m profile
  · exact site530 m profile
  · exact site531 m profile
  · exact site532 m profile
  · exact site533 m profile
  · exact site534 m profile
  · exact site535 m profile
  · exact site536 m profile
  · exact site537 m profile
  · exact site538 m profile
  · exact site539 m profile
  · exact site540 m profile
  · exact site541 m profile
  · exact site542 m profile
  · exact site543 m profile
  · exact site544 m profile

private def indexes := sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4 ++ sites5 ++ sites6 ++ sites7 ++ sites8 ++ sites9 ++ sites10 ++ sites11

theorem checked : Body chunks decoder := by
  have packed : chunks.all (fun b =>
      @decide (ChunkPacked b) (by unfold ChunkPacked; infer_instance)) = true := by decide +kernel
  have valid : chunks.all (fun b => (decoder b).any allowedOp) = true := by decide +kernel
  refine ⟨fun b h => @of_decide_eq_true (ChunkPacked b) (by unfold ChunkPacked; infer_instance)
    (List.all_eq_true.mp packed b h), List.all_eq_true.mp valid, ?_⟩
  have cover : List.range chunks.length = indexes := by decide +kernel
  intro m profile i h
  have hit : i ∈ indexes := cover ▸ List.mem_range.mpr h
  simp only [indexes,List.mem_append,or_assoc] at hit
  rcases hit with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact part0 m profile i h0
  · exact part1 m profile i h1
  · exact part2 m profile i h2
  · exact part3 m profile i h3
  · exact part4 m profile i h4
  · exact part5 m profile i h5
  · exact part6 m profile i h6
  · exact part7 m profile i h7
  · exact part8 m profile i h8
  · exact part9 m profile i h9
  · exact part10 m profile i h10
  · exact part11 m profile i h11

end Discv5.IDSign.RISCV64.Linux.Verify
