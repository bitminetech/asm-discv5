import ImportedProofs.Secp256k1Sign.LinuxBody
import Proofs.Secp256k1PointMul.RISCVLinked

namespace Discv5.IDSign.RISCV64.Linux.FieldMul
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev chunks := (Crypto.Secp256k1.PointMul.RISCV64.imagesAt 0).bytes (.add (.field .mul))
private abbrev decoder := (Crypto.Secp256k1.PointMul.RISCV64.imagesAt 0).decoder (.add (.field .mul))

curve_site16 site0 chunks decoder 0 (0x1101#16)
curve_site16 site1 chunks decoder 1 (0xe022#16)
curve_site16 site2 chunks decoder 2 (0xe426#16)
curve_site16 site3 chunks decoder 3 (0xe84a#16)
curve_site16 site4 chunks decoder 4 (0xec4e#16)
curve_site16 site5 chunks decoder 5 (0x82aa#16)
curve_site16 site6 chunks decoder 6 (0x8536#16)
curve_site16 site7 chunks decoder 7 (0x86b2#16)
curve_site16 site8 chunks decoder 8 (0x862e#16)
curve_site16 site9 chunks decoder 9 (0x8596#16)
curve_site16 site10 chunks decoder 10 (0x6198#16)
curve_site16 site11 chunks decoder 11 (0x659c#16)
curve_site32 site12 chunks decoder 12 (0x0105b803#32)
curve_site32 site13 chunks decoder 13 (0x0185b883#32)
curve_site16 site14 chunks decoder 14 (0x4281#16)
curve_site16 site15 chunks decoder 15 (0x4301#16)
curve_site16 site16 chunks decoder 16 (0x4381#16)
curve_site16 site17 chunks decoder 17 (0x4e01#16)
curve_site16 site18 chunks decoder 18 (0x4e81#16)
curve_site32 site19 chunks decoder 19 (0x00063f83#32)
curve_site16 site20 chunks decoder 20 (0x4981#16)
curve_site32 site21 chunks decoder 21 (0x03f704b3#32)
curve_site32 site22 chunks decoder 22 (0x03f73933#32)
curve_site16 site23 chunks decoder 23 (0x92a6#16)
curve_site32 site24 chunks decoder 24 (0x0092b4b3#32)
curve_site16 site25 chunks decoder 25 (0x92ce#16)
curve_site32 site26 chunks decoder 26 (0x0132b9b3#32)
curve_site16 site27 chunks decoder 27 (0x99a6#16)
curve_site16 site28 chunks decoder 28 (0x99ca#16)
curve_site32 site29 chunks decoder 29 (0x03f784b3#32)
curve_site32 site30 chunks decoder 30 (0x03f7b933#32)
curve_site16 site31 chunks decoder 31 (0x9326#16)
curve_site32 site32 chunks decoder 32 (0x009334b3#32)
curve_site16 site33 chunks decoder 33 (0x934e#16)
curve_site32 site34 chunks decoder 34 (0x013339b3#32)
curve_site16 site35 chunks decoder 35 (0x99a6#16)
curve_site16 site36 chunks decoder 36 (0x99ca#16)
curve_site32 site37 chunks decoder 37 (0x03f804b3#32)
curve_site32 site38 chunks decoder 38 (0x03f83933#32)
curve_site16 site39 chunks decoder 39 (0x93a6#16)
curve_site32 site40 chunks decoder 40 (0x0093b4b3#32)
curve_site16 site41 chunks decoder 41 (0x93ce#16)
curve_site32 site42 chunks decoder 42 (0x0133b9b3#32)
curve_site16 site43 chunks decoder 43 (0x99a6#16)
curve_site16 site44 chunks decoder 44 (0x99ca#16)
curve_site32 site45 chunks decoder 45 (0x03f884b3#32)
curve_site32 site46 chunks decoder 46 (0x03f8b933#32)
curve_site16 site47 chunks decoder 47 (0x9e26#16)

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

curve_site32 site48 chunks decoder 48 (0x009e34b3#32)
curve_site16 site49 chunks decoder 49 (0x9e4e#16)
curve_site32 site50 chunks decoder 50 (0x013e39b3#32)
curve_site16 site51 chunks decoder 51 (0x99a6#16)
curve_site16 site52 chunks decoder 52 (0x99ca#16)
curve_site16 site53 chunks decoder 53 (0x9ece#16)
curve_site32 site54 chunks decoder 54 (0x013ebf33#32)
curve_site16 site55 chunks decoder 55 (0x7280#16)
curve_site32 site56 chunks decoder 56 (0x02828433#32)
curve_site16 site57 chunks decoder 57 (0x4981#16)
curve_site16 site58 chunks decoder 58 (0x6284#16)
curve_site32 site59 chunks decoder 59 (0x02943933#32)
curve_site32 site60 chunks decoder 60 (0x029404b3#32)
curve_site16 site61 chunks decoder 61 (0x92a6#16)
curve_site32 site62 chunks decoder 62 (0x0092b4b3#32)
curve_site16 site63 chunks decoder 63 (0x92ce#16)
curve_site32 site64 chunks decoder 64 (0x0132b9b3#32)
curve_site16 site65 chunks decoder 65 (0x99a6#16)
curve_site16 site66 chunks decoder 66 (0x99ca#16)
curve_site16 site67 chunks decoder 67 (0x6684#16)
curve_site32 site68 chunks decoder 68 (0x02943933#32)
curve_site32 site69 chunks decoder 69 (0x029404b3#32)
curve_site16 site70 chunks decoder 70 (0x9326#16)
curve_site32 site71 chunks decoder 71 (0x009334b3#32)
curve_site16 site72 chunks decoder 72 (0x934e#16)
curve_site32 site73 chunks decoder 73 (0x013339b3#32)
curve_site16 site74 chunks decoder 74 (0x99a6#16)
curve_site16 site75 chunks decoder 75 (0x99ca#16)
curve_site16 site76 chunks decoder 76 (0x6a84#16)
curve_site32 site77 chunks decoder 77 (0x02943933#32)
curve_site32 site78 chunks decoder 78 (0x029404b3#32)
curve_site16 site79 chunks decoder 79 (0x93a6#16)
curve_site32 site80 chunks decoder 80 (0x0093b4b3#32)
curve_site16 site81 chunks decoder 81 (0x93ce#16)
curve_site32 site82 chunks decoder 82 (0x0133b9b3#32)
curve_site16 site83 chunks decoder 83 (0x99a6#16)
curve_site16 site84 chunks decoder 84 (0x99ca#16)
curve_site16 site85 chunks decoder 85 (0x6e84#16)
curve_site32 site86 chunks decoder 86 (0x02943933#32)
curve_site32 site87 chunks decoder 87 (0x029404b3#32)
curve_site16 site88 chunks decoder 88 (0x9e26#16)
curve_site32 site89 chunks decoder 89 (0x009e34b3#32)
curve_site16 site90 chunks decoder 90 (0x9e4e#16)
curve_site32 site91 chunks decoder 91 (0x013e39b3#32)
curve_site16 site92 chunks decoder 92 (0x99a6#16)
curve_site16 site93 chunks decoder 93 (0x99ca#16)
curve_site16 site94 chunks decoder 94 (0x9ece#16)
curve_site32 site95 chunks decoder 95 (0x013eb4b3#32)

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

curve_site16 site96 chunks decoder 96 (0x9f26#16)
curve_site16 site97 chunks decoder 97 (0x829a#16)
curve_site16 site98 chunks decoder 98 (0x831e#16)
curve_site16 site99 chunks decoder 99 (0x83f2#16)
curve_site16 site100 chunks decoder 100 (0x8e76#16)
curve_site16 site101 chunks decoder 101 (0x8efa#16)
curve_site32 site102 chunks decoder 102 (0x00863f83#32)
curve_site16 site103 chunks decoder 103 (0x4981#16)
curve_site32 site104 chunks decoder 104 (0x03f704b3#32)
curve_site32 site105 chunks decoder 105 (0x03f73933#32)
curve_site16 site106 chunks decoder 106 (0x92a6#16)
curve_site32 site107 chunks decoder 107 (0x0092b4b3#32)
curve_site16 site108 chunks decoder 108 (0x92ce#16)
curve_site32 site109 chunks decoder 109 (0x0132b9b3#32)
curve_site16 site110 chunks decoder 110 (0x99a6#16)
curve_site16 site111 chunks decoder 111 (0x99ca#16)
curve_site32 site112 chunks decoder 112 (0x03f784b3#32)
curve_site32 site113 chunks decoder 113 (0x03f7b933#32)
curve_site16 site114 chunks decoder 114 (0x9326#16)
curve_site32 site115 chunks decoder 115 (0x009334b3#32)
curve_site16 site116 chunks decoder 116 (0x934e#16)
curve_site32 site117 chunks decoder 117 (0x013339b3#32)
curve_site16 site118 chunks decoder 118 (0x99a6#16)
curve_site16 site119 chunks decoder 119 (0x99ca#16)
curve_site32 site120 chunks decoder 120 (0x03f804b3#32)
curve_site32 site121 chunks decoder 121 (0x03f83933#32)
curve_site16 site122 chunks decoder 122 (0x93a6#16)
curve_site32 site123 chunks decoder 123 (0x0093b4b3#32)
curve_site16 site124 chunks decoder 124 (0x93ce#16)
curve_site32 site125 chunks decoder 125 (0x0133b9b3#32)
curve_site16 site126 chunks decoder 126 (0x99a6#16)
curve_site16 site127 chunks decoder 127 (0x99ca#16)
curve_site32 site128 chunks decoder 128 (0x03f884b3#32)
curve_site32 site129 chunks decoder 129 (0x03f8b933#32)
curve_site16 site130 chunks decoder 130 (0x9e26#16)
curve_site32 site131 chunks decoder 131 (0x009e34b3#32)
curve_site16 site132 chunks decoder 132 (0x9e4e#16)
curve_site32 site133 chunks decoder 133 (0x013e39b3#32)
curve_site16 site134 chunks decoder 134 (0x99a6#16)
curve_site16 site135 chunks decoder 135 (0x99ca#16)
curve_site16 site136 chunks decoder 136 (0x9ece#16)
curve_site32 site137 chunks decoder 137 (0x013ebf33#32)
curve_site16 site138 chunks decoder 138 (0x7280#16)
curve_site32 site139 chunks decoder 139 (0x02828433#32)
curve_site16 site140 chunks decoder 140 (0x4981#16)
curve_site16 site141 chunks decoder 141 (0x6284#16)
curve_site32 site142 chunks decoder 142 (0x02943933#32)
curve_site32 site143 chunks decoder 143 (0x029404b3#32)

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

curve_site16 site144 chunks decoder 144 (0x92a6#16)
curve_site32 site145 chunks decoder 145 (0x0092b4b3#32)
curve_site16 site146 chunks decoder 146 (0x92ce#16)
curve_site32 site147 chunks decoder 147 (0x0132b9b3#32)
curve_site16 site148 chunks decoder 148 (0x99a6#16)
curve_site16 site149 chunks decoder 149 (0x99ca#16)
curve_site16 site150 chunks decoder 150 (0x6684#16)
curve_site32 site151 chunks decoder 151 (0x02943933#32)
curve_site32 site152 chunks decoder 152 (0x029404b3#32)
curve_site16 site153 chunks decoder 153 (0x9326#16)
curve_site32 site154 chunks decoder 154 (0x009334b3#32)
curve_site16 site155 chunks decoder 155 (0x934e#16)
curve_site32 site156 chunks decoder 156 (0x013339b3#32)
curve_site16 site157 chunks decoder 157 (0x99a6#16)
curve_site16 site158 chunks decoder 158 (0x99ca#16)
curve_site16 site159 chunks decoder 159 (0x6a84#16)
curve_site32 site160 chunks decoder 160 (0x02943933#32)
curve_site32 site161 chunks decoder 161 (0x029404b3#32)
curve_site16 site162 chunks decoder 162 (0x93a6#16)
curve_site32 site163 chunks decoder 163 (0x0093b4b3#32)
curve_site16 site164 chunks decoder 164 (0x93ce#16)
curve_site32 site165 chunks decoder 165 (0x0133b9b3#32)
curve_site16 site166 chunks decoder 166 (0x99a6#16)
curve_site16 site167 chunks decoder 167 (0x99ca#16)
curve_site16 site168 chunks decoder 168 (0x6e84#16)
curve_site32 site169 chunks decoder 169 (0x02943933#32)
curve_site32 site170 chunks decoder 170 (0x029404b3#32)
curve_site16 site171 chunks decoder 171 (0x9e26#16)
curve_site32 site172 chunks decoder 172 (0x009e34b3#32)
curve_site16 site173 chunks decoder 173 (0x9e4e#16)
curve_site32 site174 chunks decoder 174 (0x013e39b3#32)
curve_site16 site175 chunks decoder 175 (0x99a6#16)
curve_site16 site176 chunks decoder 176 (0x99ca#16)
curve_site16 site177 chunks decoder 177 (0x9ece#16)
curve_site32 site178 chunks decoder 178 (0x013eb4b3#32)
curve_site16 site179 chunks decoder 179 (0x9f26#16)
curve_site16 site180 chunks decoder 180 (0x829a#16)
curve_site16 site181 chunks decoder 181 (0x831e#16)
curve_site16 site182 chunks decoder 182 (0x83f2#16)
curve_site16 site183 chunks decoder 183 (0x8e76#16)
curve_site16 site184 chunks decoder 184 (0x8efa#16)
curve_site32 site185 chunks decoder 185 (0x01063f83#32)
curve_site16 site186 chunks decoder 186 (0x4981#16)
curve_site32 site187 chunks decoder 187 (0x03f704b3#32)
curve_site32 site188 chunks decoder 188 (0x03f73933#32)
curve_site16 site189 chunks decoder 189 (0x92a6#16)
curve_site32 site190 chunks decoder 190 (0x0092b4b3#32)
curve_site16 site191 chunks decoder 191 (0x92ce#16)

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

curve_site32 site192 chunks decoder 192 (0x0132b9b3#32)
curve_site16 site193 chunks decoder 193 (0x99a6#16)
curve_site16 site194 chunks decoder 194 (0x99ca#16)
curve_site32 site195 chunks decoder 195 (0x03f784b3#32)
curve_site32 site196 chunks decoder 196 (0x03f7b933#32)
curve_site16 site197 chunks decoder 197 (0x9326#16)
curve_site32 site198 chunks decoder 198 (0x009334b3#32)
curve_site16 site199 chunks decoder 199 (0x934e#16)
curve_site32 site200 chunks decoder 200 (0x013339b3#32)
curve_site16 site201 chunks decoder 201 (0x99a6#16)
curve_site16 site202 chunks decoder 202 (0x99ca#16)
curve_site32 site203 chunks decoder 203 (0x03f804b3#32)
curve_site32 site204 chunks decoder 204 (0x03f83933#32)
curve_site16 site205 chunks decoder 205 (0x93a6#16)
curve_site32 site206 chunks decoder 206 (0x0093b4b3#32)
curve_site16 site207 chunks decoder 207 (0x93ce#16)
curve_site32 site208 chunks decoder 208 (0x0133b9b3#32)
curve_site16 site209 chunks decoder 209 (0x99a6#16)
curve_site16 site210 chunks decoder 210 (0x99ca#16)
curve_site32 site211 chunks decoder 211 (0x03f884b3#32)
curve_site32 site212 chunks decoder 212 (0x03f8b933#32)
curve_site16 site213 chunks decoder 213 (0x9e26#16)
curve_site32 site214 chunks decoder 214 (0x009e34b3#32)
curve_site16 site215 chunks decoder 215 (0x9e4e#16)
curve_site32 site216 chunks decoder 216 (0x013e39b3#32)
curve_site16 site217 chunks decoder 217 (0x99a6#16)
curve_site16 site218 chunks decoder 218 (0x99ca#16)
curve_site16 site219 chunks decoder 219 (0x9ece#16)
curve_site32 site220 chunks decoder 220 (0x013ebf33#32)
curve_site16 site221 chunks decoder 221 (0x7280#16)
curve_site32 site222 chunks decoder 222 (0x02828433#32)
curve_site16 site223 chunks decoder 223 (0x4981#16)
curve_site16 site224 chunks decoder 224 (0x6284#16)
curve_site32 site225 chunks decoder 225 (0x02943933#32)
curve_site32 site226 chunks decoder 226 (0x029404b3#32)
curve_site16 site227 chunks decoder 227 (0x92a6#16)
curve_site32 site228 chunks decoder 228 (0x0092b4b3#32)
curve_site16 site229 chunks decoder 229 (0x92ce#16)
curve_site32 site230 chunks decoder 230 (0x0132b9b3#32)
curve_site16 site231 chunks decoder 231 (0x99a6#16)
curve_site16 site232 chunks decoder 232 (0x99ca#16)
curve_site16 site233 chunks decoder 233 (0x6684#16)
curve_site32 site234 chunks decoder 234 (0x02943933#32)
curve_site32 site235 chunks decoder 235 (0x029404b3#32)
curve_site16 site236 chunks decoder 236 (0x9326#16)
curve_site32 site237 chunks decoder 237 (0x009334b3#32)
curve_site16 site238 chunks decoder 238 (0x934e#16)
curve_site32 site239 chunks decoder 239 (0x013339b3#32)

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

curve_site16 site240 chunks decoder 240 (0x99a6#16)
curve_site16 site241 chunks decoder 241 (0x99ca#16)
curve_site16 site242 chunks decoder 242 (0x6a84#16)
curve_site32 site243 chunks decoder 243 (0x02943933#32)
curve_site32 site244 chunks decoder 244 (0x029404b3#32)
curve_site16 site245 chunks decoder 245 (0x93a6#16)
curve_site32 site246 chunks decoder 246 (0x0093b4b3#32)
curve_site16 site247 chunks decoder 247 (0x93ce#16)
curve_site32 site248 chunks decoder 248 (0x0133b9b3#32)
curve_site16 site249 chunks decoder 249 (0x99a6#16)
curve_site16 site250 chunks decoder 250 (0x99ca#16)
curve_site16 site251 chunks decoder 251 (0x6e84#16)
curve_site32 site252 chunks decoder 252 (0x02943933#32)
curve_site32 site253 chunks decoder 253 (0x029404b3#32)
curve_site16 site254 chunks decoder 254 (0x9e26#16)
curve_site32 site255 chunks decoder 255 (0x009e34b3#32)
curve_site16 site256 chunks decoder 256 (0x9e4e#16)
curve_site32 site257 chunks decoder 257 (0x013e39b3#32)
curve_site16 site258 chunks decoder 258 (0x99a6#16)
curve_site16 site259 chunks decoder 259 (0x99ca#16)
curve_site16 site260 chunks decoder 260 (0x9ece#16)
curve_site32 site261 chunks decoder 261 (0x013eb4b3#32)
curve_site16 site262 chunks decoder 262 (0x9f26#16)
curve_site16 site263 chunks decoder 263 (0x829a#16)
curve_site16 site264 chunks decoder 264 (0x831e#16)
curve_site16 site265 chunks decoder 265 (0x83f2#16)
curve_site16 site266 chunks decoder 266 (0x8e76#16)
curve_site16 site267 chunks decoder 267 (0x8efa#16)
curve_site32 site268 chunks decoder 268 (0x01863f83#32)
curve_site16 site269 chunks decoder 269 (0x4981#16)
curve_site32 site270 chunks decoder 270 (0x03f704b3#32)
curve_site32 site271 chunks decoder 271 (0x03f73933#32)
curve_site16 site272 chunks decoder 272 (0x92a6#16)
curve_site32 site273 chunks decoder 273 (0x0092b4b3#32)
curve_site16 site274 chunks decoder 274 (0x92ce#16)
curve_site32 site275 chunks decoder 275 (0x0132b9b3#32)
curve_site16 site276 chunks decoder 276 (0x99a6#16)
curve_site16 site277 chunks decoder 277 (0x99ca#16)
curve_site32 site278 chunks decoder 278 (0x03f784b3#32)
curve_site32 site279 chunks decoder 279 (0x03f7b933#32)
curve_site16 site280 chunks decoder 280 (0x9326#16)
curve_site32 site281 chunks decoder 281 (0x009334b3#32)
curve_site16 site282 chunks decoder 282 (0x934e#16)
curve_site32 site283 chunks decoder 283 (0x013339b3#32)
curve_site16 site284 chunks decoder 284 (0x99a6#16)
curve_site16 site285 chunks decoder 285 (0x99ca#16)
curve_site32 site286 chunks decoder 286 (0x03f804b3#32)
curve_site32 site287 chunks decoder 287 (0x03f83933#32)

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

curve_site16 site288 chunks decoder 288 (0x93a6#16)
curve_site32 site289 chunks decoder 289 (0x0093b4b3#32)
curve_site16 site290 chunks decoder 290 (0x93ce#16)
curve_site32 site291 chunks decoder 291 (0x0133b9b3#32)
curve_site16 site292 chunks decoder 292 (0x99a6#16)
curve_site16 site293 chunks decoder 293 (0x99ca#16)
curve_site32 site294 chunks decoder 294 (0x03f884b3#32)
curve_site32 site295 chunks decoder 295 (0x03f8b933#32)
curve_site16 site296 chunks decoder 296 (0x9e26#16)
curve_site32 site297 chunks decoder 297 (0x009e34b3#32)
curve_site16 site298 chunks decoder 298 (0x9e4e#16)
curve_site32 site299 chunks decoder 299 (0x013e39b3#32)
curve_site16 site300 chunks decoder 300 (0x99a6#16)
curve_site16 site301 chunks decoder 301 (0x99ca#16)
curve_site16 site302 chunks decoder 302 (0x9ece#16)
curve_site32 site303 chunks decoder 303 (0x013ebf33#32)
curve_site16 site304 chunks decoder 304 (0x7280#16)
curve_site32 site305 chunks decoder 305 (0x02828433#32)
curve_site16 site306 chunks decoder 306 (0x4981#16)
curve_site16 site307 chunks decoder 307 (0x6284#16)
curve_site32 site308 chunks decoder 308 (0x02943933#32)
curve_site32 site309 chunks decoder 309 (0x029404b3#32)
curve_site16 site310 chunks decoder 310 (0x92a6#16)
curve_site32 site311 chunks decoder 311 (0x0092b4b3#32)
curve_site16 site312 chunks decoder 312 (0x92ce#16)
curve_site32 site313 chunks decoder 313 (0x0132b9b3#32)
curve_site16 site314 chunks decoder 314 (0x99a6#16)
curve_site16 site315 chunks decoder 315 (0x99ca#16)
curve_site16 site316 chunks decoder 316 (0x6684#16)
curve_site32 site317 chunks decoder 317 (0x02943933#32)
curve_site32 site318 chunks decoder 318 (0x029404b3#32)
curve_site16 site319 chunks decoder 319 (0x9326#16)
curve_site32 site320 chunks decoder 320 (0x009334b3#32)
curve_site16 site321 chunks decoder 321 (0x934e#16)
curve_site32 site322 chunks decoder 322 (0x013339b3#32)
curve_site16 site323 chunks decoder 323 (0x99a6#16)
curve_site16 site324 chunks decoder 324 (0x99ca#16)
curve_site16 site325 chunks decoder 325 (0x6a84#16)
curve_site32 site326 chunks decoder 326 (0x02943933#32)
curve_site32 site327 chunks decoder 327 (0x029404b3#32)
curve_site16 site328 chunks decoder 328 (0x93a6#16)
curve_site32 site329 chunks decoder 329 (0x0093b4b3#32)
curve_site16 site330 chunks decoder 330 (0x93ce#16)
curve_site32 site331 chunks decoder 331 (0x0133b9b3#32)
curve_site16 site332 chunks decoder 332 (0x99a6#16)
curve_site16 site333 chunks decoder 333 (0x99ca#16)
curve_site16 site334 chunks decoder 334 (0x6e84#16)
curve_site32 site335 chunks decoder 335 (0x02943933#32)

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

curve_site32 site336 chunks decoder 336 (0x029404b3#32)
curve_site16 site337 chunks decoder 337 (0x9e26#16)
curve_site32 site338 chunks decoder 338 (0x009e34b3#32)
curve_site16 site339 chunks decoder 339 (0x9e4e#16)
curve_site32 site340 chunks decoder 340 (0x013e39b3#32)
curve_site16 site341 chunks decoder 341 (0x99a6#16)
curve_site16 site342 chunks decoder 342 (0x99ca#16)
curve_site16 site343 chunks decoder 343 (0x9ece#16)
curve_site32 site344 chunks decoder 344 (0x013eb4b3#32)
curve_site16 site345 chunks decoder 345 (0x9f26#16)
curve_site16 site346 chunks decoder 346 (0x829a#16)
curve_site16 site347 chunks decoder 347 (0x831e#16)
curve_site16 site348 chunks decoder 348 (0x83f2#16)
curve_site16 site349 chunks decoder 349 (0x8e76#16)
curve_site16 site350 chunks decoder 350 (0x8efa#16)
curve_site16 site351 chunks decoder 351 (0x4481#16)
curve_site16 site352 chunks decoder 352 (0x6280#16)
curve_site32 site353 chunks decoder 353 (0x0082b933#32)
curve_site32 site354 chunks decoder 354 (0x40828733#32)
curve_site32 site355 chunks decoder 355 (0x009739b3#32)
curve_site16 site356 chunks decoder 356 (0x8f05#16)
curve_site32 site357 chunks decoder 357 (0x013964b3#32)
curve_site16 site358 chunks decoder 358 (0x6680#16)
curve_site32 site359 chunks decoder 359 (0x00833933#32)
curve_site32 site360 chunks decoder 360 (0x408307b3#32)
curve_site32 site361 chunks decoder 361 (0x0097b9b3#32)
curve_site16 site362 chunks decoder 362 (0x8f85#16)
curve_site32 site363 chunks decoder 363 (0x013964b3#32)
curve_site16 site364 chunks decoder 364 (0x6a80#16)
curve_site32 site365 chunks decoder 365 (0x0083b933#32)
curve_site32 site366 chunks decoder 366 (0x40838833#32)
curve_site32 site367 chunks decoder 367 (0x009839b3#32)
curve_site32 site368 chunks decoder 368 (0x40980833#32)
curve_site32 site369 chunks decoder 369 (0x013964b3#32)
curve_site16 site370 chunks decoder 370 (0x6e80#16)
curve_site32 site371 chunks decoder 371 (0x008e3933#32)
curve_site32 site372 chunks decoder 372 (0x408e08b3#32)
curve_site32 site373 chunks decoder 373 (0x0098b9b3#32)
curve_site32 site374 chunks decoder 374 (0x409888b3#32)
curve_site32 site375 chunks decoder 375 (0x013964b3#32)
curve_site32 site376 chunks decoder 376 (0x009eb933#32)
curve_site16 site377 chunks decoder 377 (0x197d#16)
curve_site32 site378 chunks decoder 378 (0x005749b3#32)
curve_site32 site379 chunks decoder 379 (0x0129f9b3#32)
curve_site32 site380 chunks decoder 380 (0x0132c2b3#32)
curve_site32 site381 chunks decoder 381 (0x0067c9b3#32)
curve_site32 site382 chunks decoder 382 (0x0129f9b3#32)
curve_site32 site383 chunks decoder 383 (0x01334333#32)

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

curve_site32 site384 chunks decoder 384 (0x007849b3#32)
curve_site32 site385 chunks decoder 385 (0x0129f9b3#32)
curve_site32 site386 chunks decoder 386 (0x0133c3b3#32)
curve_site32 site387 chunks decoder 387 (0x01c8c9b3#32)
curve_site32 site388 chunks decoder 388 (0x0129f9b3#32)
curve_site32 site389 chunks decoder 389 (0x013e4e33#32)
curve_site32 site390 chunks decoder 390 (0x00553023#32)
curve_site32 site391 chunks decoder 391 (0x00653423#32)
curve_site32 site392 chunks decoder 392 (0x00753823#32)
curve_site32 site393 chunks decoder 393 (0x01c53c23#32)
curve_site16 site394 chunks decoder 394 (0x4501#16)
curve_site16 site395 chunks decoder 395 (0x6402#16)
curve_site16 site396 chunks decoder 396 (0x64a2#16)
curve_site16 site397 chunks decoder 397 (0x6942#16)
curve_site16 site398 chunks decoder 398 (0x69e2#16)
curve_site16 site399 chunks decoder 399 (0x6105#16)
curve_site16 site400 chunks decoder 400 (0x8082#16)

private def sites8 : List Nat := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400]

private theorem part8 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites8) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private def indexes := sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4 ++ sites5 ++ sites6 ++ sites7 ++ sites8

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
  rcases hit with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact part0 m profile i h0
  · exact part1 m profile i h1
  · exact part2 m profile i h2
  · exact part3 m profile i h3
  · exact part4 m profile i h4
  · exact part5 m profile i h5
  · exact part6 m profile i h6
  · exact part7 m profile i h7
  · exact part8 m profile i h8

end Discv5.IDSign.RISCV64.Linux.FieldMul
