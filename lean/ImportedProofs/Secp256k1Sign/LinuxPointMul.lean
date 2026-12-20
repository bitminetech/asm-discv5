import ImportedProofs.Secp256k1Sign.LinuxBody
import Proofs.Secp256k1PointMul.RISCVLinked

namespace Discv5.IDSign.RISCV64.Linux.PointMul
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev chunks := (Crypto.Secp256k1.PointMul.RISCV64.imagesAt 0).bytes .main
private abbrev decoder := (Crypto.Secp256k1.PointMul.RISCV64.imagesAt 0).decoder .main

curve_site16 site0 chunks decoder 0 (0x7165#16)
curve_site16 site1 chunks decoder 1 (0xf206#16)
curve_site16 site2 chunks decoder 2 (0xf622#16)
curve_site16 site3 chunks decoder 3 (0xfa26#16)
curve_site16 site4 chunks decoder 4 (0xfe4a#16)
curve_site16 site5 chunks decoder 5 (0xe2ce#16)
curve_site16 site6 chunks decoder 6 (0xe6d2#16)
curve_site16 site7 chunks decoder 7 (0xead6#16)
curve_site16 site8 chunks decoder 8 (0xeeda#16)
curve_site16 site9 chunks decoder 9 (0xf2de#16)
curve_site16 site10 chunks decoder 10 (0xf6e2#16)
curve_site16 site11 chunks decoder 11 (0xfae6#16)
curve_site16 site12 chunks decoder 12 (0xfeea#16)
curve_site16 site13 chunks decoder 13 (0xe36e#16)
curve_site16 site14 chunks decoder 14 (0x84b2#16)
curve_site16 site15 chunks decoder 15 (0x892e#16)
curve_site32 site16 chunks decoder 16 (0x00001d97#32)
curve_site32 site17 chunks decoder 17 (0xd78d8d93#32)
curve_site32 site18 chunks decoder 18 (0x00053283#32)
curve_site16 site19 chunks decoder 19 (0xe196#16)
curve_site32 site20 chunks decoder 20 (0x00853283#32)
curve_site16 site21 chunks decoder 21 (0xe596#16)
curve_site32 site22 chunks decoder 22 (0x01053283#32)
curve_site16 site23 chunks decoder 23 (0xe996#16)
curve_site32 site24 chunks decoder 24 (0x01853283#32)
curve_site16 site25 chunks decoder 25 (0xed96#16)
curve_site32 site26 chunks decoder 26 (0x02053283#32)
curve_site16 site27 chunks decoder 27 (0xf196#16)
curve_site32 site28 chunks decoder 28 (0x02853283#32)
curve_site16 site29 chunks decoder 29 (0xf596#16)
curve_site32 site30 chunks decoder 30 (0x03053283#32)
curve_site16 site31 chunks decoder 31 (0xf996#16)
curve_site32 site32 chunks decoder 32 (0x03853283#32)
curve_site16 site33 chunks decoder 33 (0xfd96#16)
curve_site32 site34 chunks decoder 34 (0x04053283#32)
curve_site16 site35 chunks decoder 35 (0xe216#16)
curve_site32 site36 chunks decoder 36 (0x04853283#32)
curve_site16 site37 chunks decoder 37 (0xe616#16)
curve_site32 site38 chunks decoder 38 (0x05053283#32)
curve_site16 site39 chunks decoder 39 (0xea16#16)
curve_site32 site40 chunks decoder 40 (0x05853283#32)
curve_site16 site41 chunks decoder 41 (0xee16#16)
curve_site16 site42 chunks decoder 42 (0xe002#16)
curve_site16 site43 chunks decoder 43 (0xe402#16)
curve_site16 site44 chunks decoder 44 (0xe802#16)
curve_site16 site45 chunks decoder 45 (0xec02#16)
curve_site32 site46 chunks decoder 46 (0x028db283#32)
curve_site16 site47 chunks decoder 47 (0xf016#16)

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

curve_site32 site48 chunks decoder 48 (0x030db283#32)
curve_site16 site49 chunks decoder 49 (0xf416#16)
curve_site32 site50 chunks decoder 50 (0x038db283#32)
curve_site16 site51 chunks decoder 51 (0xf816#16)
curve_site32 site52 chunks decoder 52 (0x040db283#32)
curve_site16 site53 chunks decoder 53 (0xfc16#16)
curve_site16 site54 chunks decoder 54 (0xe082#16)
curve_site16 site55 chunks decoder 55 (0xe482#16)
curve_site16 site56 chunks decoder 56 (0xe882#16)
curve_site16 site57 chunks decoder 57 (0xec82#16)
curve_site32 site58 chunks decoder 58 (0x0ff00993#32)
curve_site16 site59 chunks decoder 59 (0x850a#16)
curve_site16 site60 chunks decoder 60 (0x108c#16)
curve_site32 site61 chunks decoder 61 (0x390000ef#32)
curve_site16 site62 chunks decoder 62 (0x1088#16)
curve_site16 site63 chunks decoder 63 (0x018c#16)
curve_site16 site64 chunks decoder 64 (0x860a#16)
curve_site32 site65 chunks decoder 65 (0x0b6000ef#32)
curve_site32 site66 chunks decoder 66 (0x0069d293#32)
curve_site16 site67 chunks decoder 67 (0x028e#16)
curve_site16 site68 chunks decoder 68 (0x92ca#16)
curve_site32 site69 chunks decoder 69 (0x0002b283#32)
curve_site32 site70 chunks decoder 70 (0x0132d2b3#32)
curve_site32 site71 chunks decoder 71 (0x0012f293#32)
curve_site16 site72 chunks decoder 72 (0x12fd#16)
curve_site16 site73 chunks decoder 73 (0x4301#16)
curve_site32 site74 chunks decoder 74 (0x006103b3#32)
curve_site32 site75 chunks decoder 75 (0x0003be03#32)
curve_site32 site76 chunks decoder 76 (0x0603be83#32)
curve_site32 site77 chunks decoder 77 (0x01ceceb3#32)
curve_site32 site78 chunks decoder 78 (0x005efeb3#32)
curve_site32 site79 chunks decoder 79 (0x01de4e33#32)
curve_site32 site80 chunks decoder 80 (0x01c3b023#32)
curve_site16 site81 chunks decoder 81 (0x0321#16)
curve_site32 site82 chunks decoder 82 (0x06000f13#32)
curve_site32 site83 chunks decoder 83 (0xfde36fe3#32)
curve_site16 site84 chunks decoder 84 (0x19fd#16)
curve_site32 site85 chunks decoder 85 (0xfa09d7e3#32)
curve_site16 site86 chunks decoder 86 (0x6282#16)
curve_site32 site87 chunks decoder 87 (0x0054b023#32)
curve_site16 site88 chunks decoder 88 (0x62a2#16)
curve_site32 site89 chunks decoder 89 (0x0054b423#32)
curve_site16 site90 chunks decoder 90 (0x62c2#16)
curve_site32 site91 chunks decoder 91 (0x0054b823#32)
curve_site16 site92 chunks decoder 92 (0x62e2#16)
curve_site32 site93 chunks decoder 93 (0x0054bc23#32)
curve_site16 site94 chunks decoder 94 (0x7282#16)
curve_site32 site95 chunks decoder 95 (0x0254b023#32)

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

curve_site16 site96 chunks decoder 96 (0x72a2#16)
curve_site32 site97 chunks decoder 97 (0x0254b423#32)
curve_site16 site98 chunks decoder 98 (0x72c2#16)
curve_site32 site99 chunks decoder 99 (0x0254b823#32)
curve_site16 site100 chunks decoder 100 (0x72e2#16)
curve_site32 site101 chunks decoder 101 (0x0254bc23#32)
curve_site16 site102 chunks decoder 102 (0x6286#16)
curve_site32 site103 chunks decoder 103 (0x0454b023#32)
curve_site16 site104 chunks decoder 104 (0x62a6#16)
curve_site32 site105 chunks decoder 105 (0x0454b423#32)
curve_site16 site106 chunks decoder 106 (0x62c6#16)
curve_site32 site107 chunks decoder 107 (0x0454b823#32)
curve_site16 site108 chunks decoder 108 (0x62e6#16)
curve_site32 site109 chunks decoder 109 (0x0454bc23#32)
curve_site16 site110 chunks decoder 110 (0x7092#16)
curve_site16 site111 chunks decoder 111 (0x7432#16)
curve_site16 site112 chunks decoder 112 (0x74d2#16)
curve_site16 site113 chunks decoder 113 (0x7972#16)
curve_site16 site114 chunks decoder 114 (0x6996#16)
curve_site16 site115 chunks decoder 115 (0x6a36#16)
curve_site16 site116 chunks decoder 116 (0x6ad6#16)
curve_site16 site117 chunks decoder 117 (0x6b76#16)
curve_site16 site118 chunks decoder 118 (0x7b96#16)
curve_site16 site119 chunks decoder 119 (0x7c36#16)
curve_site16 site120 chunks decoder 120 (0x7cd6#16)
curve_site16 site121 chunks decoder 121 (0x7d76#16)
curve_site16 site122 chunks decoder 122 (0x6d9a#16)
curve_site16 site123 chunks decoder 123 (0x6159#16)
curve_site16 site124 chunks decoder 124 (0x8082#16)

private def sites2 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124]

private theorem part2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites2) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private def indexes := sites0 ++ sites1 ++ sites2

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
  rcases hit with h0 | h1 | h2
  · exact part0 m profile i h0
  · exact part1 m profile i h1
  · exact part2 m profile i h2

end Discv5.IDSign.RISCV64.Linux.PointMul
