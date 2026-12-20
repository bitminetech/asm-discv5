import ImportedProofs.Secp256k1Sign.LinuxBody
import Proofs.Secp256k1LiftX.RISCVLinked

namespace Discv5.IDSign.RISCV64.Linux.Lift
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev chunks := (Crypto.Secp256k1.LiftX.RISCV64.imagesAt 0).bytes .wrapper
private abbrev decoder := (Crypto.Secp256k1.LiftX.RISCV64.imagesAt 0).decoder .wrapper

curve_site16 site0 chunks decoder 0 (0x7169#16)
curve_site16 site1 chunks decoder 1 (0xe186#16)
curve_site16 site2 chunks decoder 2 (0xe5a2#16)
curve_site16 site3 chunks decoder 3 (0xe9a6#16)
curve_site16 site4 chunks decoder 4 (0xedca#16)
curve_site16 site5 chunks decoder 5 (0xf1ce#16)
curve_site16 site6 chunks decoder 6 (0xf5d2#16)
curve_site16 site7 chunks decoder 7 (0xf9d6#16)
curve_site16 site8 chunks decoder 8 (0xfdda#16)
curve_site16 site9 chunks decoder 9 (0xe25e#16)
curve_site16 site10 chunks decoder 10 (0xe662#16)
curve_site16 site11 chunks decoder 11 (0xea66#16)
curve_site16 site12 chunks decoder 12 (0xee6a#16)
curve_site16 site13 chunks decoder 13 (0xf26e#16)
curve_site16 site14 chunks decoder 14 (0x84ae#16)
curve_site16 site15 chunks decoder 15 (0x892a#16)
curve_site32 site16 chunks decoder 16 (0x00001d97#32)
curve_site32 site17 chunks decoder 17 (0x048d8d93#32)
curve_site16 site18 chunks decoder 18 (0x4515#16)
curve_site32 site19 chunks decoder 19 (0x00094983#32)
curve_site32 site20 chunks decoder 20 (0xffe98293#32)
curve_site16 site21 chunks decoder 21 (0x4305#16)
curve_site32 site22 chunks decoder 22 (0x26536b63#32)
curve_site32 site23 chunks decoder 23 (0x00194883#32)
curve_site16 site24 chunks decoder 24 (0x08a2#16)
curve_site32 site25 chunks decoder 25 (0x00294f83#32)
curve_site32 site26 chunks decoder 26 (0x01f8e8b3#32)
curve_site16 site27 chunks decoder 27 (0x08a2#16)
curve_site32 site28 chunks decoder 28 (0x00394f83#32)
curve_site32 site29 chunks decoder 29 (0x01f8e8b3#32)
curve_site16 site30 chunks decoder 30 (0x08a2#16)
curve_site32 site31 chunks decoder 31 (0x00494f83#32)
curve_site32 site32 chunks decoder 32 (0x01f8e8b3#32)
curve_site16 site33 chunks decoder 33 (0x08a2#16)
curve_site32 site34 chunks decoder 34 (0x00594f83#32)
curve_site32 site35 chunks decoder 35 (0x01f8e8b3#32)
curve_site16 site36 chunks decoder 36 (0x08a2#16)
curve_site32 site37 chunks decoder 37 (0x00694f83#32)
curve_site32 site38 chunks decoder 38 (0x01f8e8b3#32)
curve_site16 site39 chunks decoder 39 (0x08a2#16)
curve_site32 site40 chunks decoder 40 (0x00794f83#32)
curve_site32 site41 chunks decoder 41 (0x01f8e8b3#32)
curve_site16 site42 chunks decoder 42 (0x08a2#16)
curve_site32 site43 chunks decoder 43 (0x00894f83#32)
curve_site32 site44 chunks decoder 44 (0x01f8e8b3#32)
curve_site32 site45 chunks decoder 45 (0x00994803#32)
curve_site16 site46 chunks decoder 46 (0x0822#16)
curve_site32 site47 chunks decoder 47 (0x00a94f83#32)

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

curve_site32 site48 chunks decoder 48 (0x01f86833#32)
curve_site16 site49 chunks decoder 49 (0x0822#16)
curve_site32 site50 chunks decoder 50 (0x00b94f83#32)
curve_site32 site51 chunks decoder 51 (0x01f86833#32)
curve_site16 site52 chunks decoder 52 (0x0822#16)
curve_site32 site53 chunks decoder 53 (0x00c94f83#32)
curve_site32 site54 chunks decoder 54 (0x01f86833#32)
curve_site16 site55 chunks decoder 55 (0x0822#16)
curve_site32 site56 chunks decoder 56 (0x00d94f83#32)
curve_site32 site57 chunks decoder 57 (0x01f86833#32)
curve_site16 site58 chunks decoder 58 (0x0822#16)
curve_site32 site59 chunks decoder 59 (0x00e94f83#32)
curve_site32 site60 chunks decoder 60 (0x01f86833#32)
curve_site16 site61 chunks decoder 61 (0x0822#16)
curve_site32 site62 chunks decoder 62 (0x00f94f83#32)
curve_site32 site63 chunks decoder 63 (0x01f86833#32)
curve_site16 site64 chunks decoder 64 (0x0822#16)
curve_site32 site65 chunks decoder 65 (0x01094f83#32)
curve_site32 site66 chunks decoder 66 (0x01f86833#32)
curve_site32 site67 chunks decoder 67 (0x01194783#32)
curve_site16 site68 chunks decoder 68 (0x07a2#16)
curve_site32 site69 chunks decoder 69 (0x01294f83#32)
curve_site32 site70 chunks decoder 70 (0x01f7e7b3#32)
curve_site16 site71 chunks decoder 71 (0x07a2#16)
curve_site32 site72 chunks decoder 72 (0x01394f83#32)
curve_site32 site73 chunks decoder 73 (0x01f7e7b3#32)
curve_site16 site74 chunks decoder 74 (0x07a2#16)
curve_site32 site75 chunks decoder 75 (0x01494f83#32)
curve_site32 site76 chunks decoder 76 (0x01f7e7b3#32)
curve_site16 site77 chunks decoder 77 (0x07a2#16)
curve_site32 site78 chunks decoder 78 (0x01594f83#32)
curve_site32 site79 chunks decoder 79 (0x01f7e7b3#32)
curve_site16 site80 chunks decoder 80 (0x07a2#16)
curve_site32 site81 chunks decoder 81 (0x01694f83#32)
curve_site32 site82 chunks decoder 82 (0x01f7e7b3#32)
curve_site16 site83 chunks decoder 83 (0x07a2#16)
curve_site32 site84 chunks decoder 84 (0x01794f83#32)
curve_site32 site85 chunks decoder 85 (0x01f7e7b3#32)
curve_site16 site86 chunks decoder 86 (0x07a2#16)
curve_site32 site87 chunks decoder 87 (0x01894f83#32)
curve_site32 site88 chunks decoder 88 (0x01f7e7b3#32)
curve_site32 site89 chunks decoder 89 (0x01994703#32)
curve_site16 site90 chunks decoder 90 (0x0722#16)
curve_site32 site91 chunks decoder 91 (0x01a94f83#32)
curve_site32 site92 chunks decoder 92 (0x01f76733#32)
curve_site16 site93 chunks decoder 93 (0x0722#16)
curve_site32 site94 chunks decoder 94 (0x01b94f83#32)
curve_site32 site95 chunks decoder 95 (0x01f76733#32)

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

curve_site16 site96 chunks decoder 96 (0x0722#16)
curve_site32 site97 chunks decoder 97 (0x01c94f83#32)
curve_site32 site98 chunks decoder 98 (0x01f76733#32)
curve_site16 site99 chunks decoder 99 (0x0722#16)
curve_site32 site100 chunks decoder 100 (0x01d94f83#32)
curve_site32 site101 chunks decoder 101 (0x01f76733#32)
curve_site16 site102 chunks decoder 102 (0x0722#16)
curve_site32 site103 chunks decoder 103 (0x01e94f83#32)
curve_site32 site104 chunks decoder 104 (0x01f76733#32)
curve_site16 site105 chunks decoder 105 (0x0722#16)
curve_site32 site106 chunks decoder 106 (0x01f94f83#32)
curve_site32 site107 chunks decoder 107 (0x01f76733#32)
curve_site16 site108 chunks decoder 108 (0x0722#16)
curve_site32 site109 chunks decoder 109 (0x02094f83#32)
curve_site32 site110 chunks decoder 110 (0x01f76733#32)
curve_site32 site111 chunks decoder 111 (0x000db303#32)
curve_site32 site112 chunks decoder 112 (0x006732b3#32)
curve_site32 site113 chunks decoder 113 (0x008db303#32)
curve_site32 site114 chunks decoder 114 (0x0067b3b3#32)
curve_site32 site115 chunks decoder 115 (0x40678e33#32)
curve_site32 site116 chunks decoder 116 (0x005e3e33#32)
curve_site32 site117 chunks decoder 117 (0x01c3e2b3#32)
curve_site32 site118 chunks decoder 118 (0x010db303#32)
curve_site32 site119 chunks decoder 119 (0x006833b3#32)
curve_site32 site120 chunks decoder 120 (0x40680e33#32)
curve_site32 site121 chunks decoder 121 (0x005e3e33#32)
curve_site32 site122 chunks decoder 122 (0x01c3e2b3#32)
curve_site32 site123 chunks decoder 123 (0x018db303#32)
curve_site32 site124 chunks decoder 124 (0x0068b3b3#32)
curve_site32 site125 chunks decoder 125 (0x40688e33#32)
curve_site32 site126 chunks decoder 126 (0x005e3e33#32)
curve_site32 site127 chunks decoder 127 (0x01c3e2b3#32)
curve_site16 site128 chunks decoder 128 (0x4515#16)
curve_site32 site129 chunks decoder 129 (0x10028263#32)
curve_site16 site130 chunks decoder 130 (0xe03a#16)
curve_site16 site131 chunks decoder 131 (0xe43e#16)
curve_site16 site132 chunks decoder 132 (0xe842#16)
curve_site16 site133 chunks decoder 133 (0xec46#16)
curve_site16 site134 chunks decoder 134 (0x850a#16)
curve_site32 site135 chunks decoder 135 (0x048d8593#32)
curve_site16 site136 chunks decoder 136 (0x866e#16)
curve_site16 site137 chunks decoder 137 (0x86a6#16)
curve_site32 site138 chunks decoder 138 (0x065000ef#32)
curve_site16 site139 chunks decoder 139 (0x8526#16)
curve_site16 site140 chunks decoder 140 (0x85a6#16)
curve_site16 site141 chunks decoder 141 (0x866e#16)
curve_site16 site142 chunks decoder 142 (0x1014#16)
curve_site32 site143 chunks decoder 143 (0x059000ef#32)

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

curve_site16 site144 chunks decoder 144 (0x1008#16)
curve_site16 site145 chunks decoder 145 (0x85a6#16)
curve_site16 site146 chunks decoder 146 (0x866e#16)
curve_site16 site147 chunks decoder 147 (0x1094#16)
curve_site32 site148 chunks decoder 148 (0x04d000ef#32)
curve_site16 site149 chunks decoder 149 (0x1088#16)
curve_site32 site150 chunks decoder 150 (0x00001597#32)
curve_site32 site151 chunks decoder 151 (0xfbe58593#32)
curve_site16 site152 chunks decoder 152 (0x866e#16)
curve_site16 site153 chunks decoder 153 (0x1014#16)
curve_site32 site154 chunks decoder 154 (0x4cb000ef#32)
curve_site16 site155 chunks decoder 155 (0x1008#16)
curve_site32 site156 chunks decoder 156 (0x00001597#32)
curve_site32 site157 chunks decoder 157 (0xfec58593#32)
curve_site16 site158 chunks decoder 158 (0x866e#16)
curve_site16 site159 chunks decoder 159 (0x0094#16)
curve_site32 site160 chunks decoder 160 (0x748000ef#32)
curve_site16 site161 chunks decoder 161 (0x0088#16)
curve_site16 site162 chunks decoder 162 (0x008c#16)
curve_site16 site163 chunks decoder 163 (0x866e#16)
curve_site16 site164 chunks decoder 164 (0x1094#16)
curve_site32 site165 chunks decoder 165 (0x01d000ef#32)
curve_site16 site166 chunks decoder 166 (0x7706#16)
curve_site16 site167 chunks decoder 167 (0x77a6#16)
curve_site16 site168 chunks decoder 168 (0x7846#16)
curve_site16 site169 chunks decoder 169 (0x78e6#16)
curve_site16 site170 chunks decoder 170 (0x7282#16)
curve_site32 site171 chunks decoder 171 (0x00574733#32)
curve_site16 site172 chunks decoder 172 (0x72a2#16)
curve_site32 site173 chunks decoder 173 (0x0057c7b3#32)
curve_site16 site174 chunks decoder 174 (0x72c2#16)
curve_site32 site175 chunks decoder 175 (0x00584833#32)
curve_site16 site176 chunks decoder 176 (0x72e2#16)
curve_site32 site177 chunks decoder 177 (0x0058c8b3#32)
curve_site16 site178 chunks decoder 178 (0x8f5d#16)
curve_site32 site179 chunks decoder 179 (0x01186833#32)
curve_site32 site180 chunks decoder 180 (0x01076733#32)
curve_site16 site181 chunks decoder 181 (0x4515#16)
curve_site16 site182 chunks decoder 182 (0xeb3d#16)
curve_site16 site183 chunks decoder 183 (0x4285#16)
curve_site16 site184 chunks decoder 184 (0xe116#16)
curve_site16 site185 chunks decoder 185 (0xe502#16)
curve_site16 site186 chunks decoder 186 (0xe902#16)
curve_site16 site187 chunks decoder 187 (0xed02#16)
curve_site16 site188 chunks decoder 188 (0x0088#16)
curve_site16 site189 chunks decoder 189 (0x010c#16)
curve_site16 site190 chunks decoder 190 (0x866e#16)
curve_site16 site191 chunks decoder 191 (0x1094#16)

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

curve_site32 site192 chunks decoder 192 (0x7d8000ef#32)
curve_site16 site193 chunks decoder 193 (0x6286#16)
curve_site32 site194 chunks decoder 194 (0x0254b023#32)
curve_site16 site195 chunks decoder 195 (0x62a6#16)
curve_site32 site196 chunks decoder 196 (0x0254b423#32)
curve_site16 site197 chunks decoder 197 (0x62c6#16)
curve_site32 site198 chunks decoder 198 (0x0254b823#32)
curve_site16 site199 chunks decoder 199 (0x62e6#16)
curve_site32 site200 chunks decoder 200 (0x0254bc23#32)
curve_site16 site201 chunks decoder 201 (0x7286#16)
curve_site32 site202 chunks decoder 202 (0x0132c2b3#32)
curve_site32 site203 chunks decoder 203 (0x0012f293#32)
curve_site32 site204 chunks decoder 204 (0x00028d63#32)
curve_site16 site205 chunks decoder 205 (0xf102#16)
curve_site16 site206 chunks decoder 206 (0xf502#16)
curve_site16 site207 chunks decoder 207 (0xf902#16)
curve_site16 site208 chunks decoder 208 (0xfd02#16)
curve_site16 site209 chunks decoder 209 (0x1108#16)
curve_site16 site210 chunks decoder 210 (0x008c#16)
curve_site16 site211 chunks decoder 211 (0x866e#16)
curve_site32 site212 chunks decoder 212 (0x02048693#32)
curve_site32 site213 chunks decoder 213 (0x51d000ef#32)
curve_site32 site214 chunks decoder 214 (0x028db283#32)
curve_site32 site215 chunks decoder 215 (0x0454b023#32)
curve_site32 site216 chunks decoder 216 (0x030db283#32)
curve_site32 site217 chunks decoder 217 (0x0454b423#32)
curve_site32 site218 chunks decoder 218 (0x038db283#32)
curve_site32 site219 chunks decoder 219 (0x0454b823#32)
curve_site32 site220 chunks decoder 220 (0x040db283#32)
curve_site32 site221 chunks decoder 221 (0x0454bc23#32)
curve_site16 site222 chunks decoder 222 (0x4501#16)
curve_site16 site223 chunks decoder 223 (0x608e#16)
curve_site16 site224 chunks decoder 224 (0x642e#16)
curve_site16 site225 chunks decoder 225 (0x64ce#16)
curve_site16 site226 chunks decoder 226 (0x696e#16)
curve_site16 site227 chunks decoder 227 (0x798e#16)
curve_site16 site228 chunks decoder 228 (0x7a2e#16)
curve_site16 site229 chunks decoder 229 (0x7ace#16)
curve_site16 site230 chunks decoder 230 (0x7b6e#16)
curve_site16 site231 chunks decoder 231 (0x6b92#16)
curve_site16 site232 chunks decoder 232 (0x6c32#16)
curve_site16 site233 chunks decoder 233 (0x6cd2#16)
curve_site16 site234 chunks decoder 234 (0x6d72#16)
curve_site16 site235 chunks decoder 235 (0x7d92#16)
curve_site16 site236 chunks decoder 236 (0x6155#16)
curve_site16 site237 chunks decoder 237 (0x8082#16)

private def sites4 : List Nat := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237]

private theorem part4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites4) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private def indexes := sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4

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
  rcases hit with h0 | h1 | h2 | h3 | h4
  · exact part0 m profile i h0
  · exact part1 m profile i h1
  · exact part2 m profile i h2
  · exact part3 m profile i h3
  · exact part4 m profile i h4

end Discv5.IDSign.RISCV64.Linux.Lift
