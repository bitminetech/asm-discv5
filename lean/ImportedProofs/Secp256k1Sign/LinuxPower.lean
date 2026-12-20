import ImportedProofs.Secp256k1Sign.LinuxBody
import Proofs.Secp256k1PointAffine.RISCVLinked

namespace Discv5.IDSign.RISCV64.Linux.Power
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev chunks := (Crypto.Secp256k1.PointAffine.RISCV64.imagesAt 0).bytes (.leaf .power)
private abbrev decoder := (Crypto.Secp256k1.PointAffine.RISCV64.imagesAt 0).decoder (.leaf .power)

curve_site16 site0 chunks decoder 0 (0x7155#16)
curve_site16 site1 chunks decoder 1 (0xf086#16)
curve_site16 site2 chunks decoder 2 (0xf4a2#16)
curve_site16 site3 chunks decoder 3 (0xf8a6#16)
curve_site16 site4 chunks decoder 4 (0xfcca#16)
curve_site16 site5 chunks decoder 5 (0xe14e#16)
curve_site16 site6 chunks decoder 6 (0xe552#16)
curve_site16 site7 chunks decoder 7 (0xe956#16)
curve_site16 site8 chunks decoder 8 (0xed5a#16)
curve_site16 site9 chunks decoder 9 (0xf15e#16)
curve_site16 site10 chunks decoder 10 (0xf562#16)
curve_site16 site11 chunks decoder 11 (0xf966#16)
curve_site16 site12 chunks decoder 12 (0xfd6a#16)
curve_site16 site13 chunks decoder 13 (0xe1ee#16)
curve_site16 site14 chunks decoder 14 (0x84b6#16)
curve_site16 site15 chunks decoder 15 (0x892e#16)
curve_site16 site16 chunks decoder 16 (0x89b2#16)
curve_site32 site17 chunks decoder 17 (0x00053283#32)
curve_site16 site18 chunks decoder 18 (0xe016#16)
curve_site32 site19 chunks decoder 19 (0x00853283#32)
curve_site16 site20 chunks decoder 20 (0xe416#16)
curve_site32 site21 chunks decoder 21 (0x01053283#32)
curve_site16 site22 chunks decoder 22 (0xe816#16)
curve_site32 site23 chunks decoder 23 (0x01853283#32)
curve_site16 site24 chunks decoder 24 (0xec16#16)
curve_site32 site25 chunks decoder 25 (0x0289b283#32)
curve_site16 site26 chunks decoder 26 (0xf016#16)
curve_site32 site27 chunks decoder 27 (0x0309b283#32)
curve_site16 site28 chunks decoder 28 (0xf416#16)
curve_site32 site29 chunks decoder 29 (0x0389b283#32)
curve_site16 site30 chunks decoder 30 (0xf816#16)
curve_site32 site31 chunks decoder 31 (0x0409b283#32)
curve_site16 site32 chunks decoder 32 (0xfc16#16)
curve_site32 site33 chunks decoder 33 (0x0ff00a13#32)
curve_site16 site34 chunks decoder 34 (0x1008#16)
curve_site16 site35 chunks decoder 35 (0x100c#16)
curve_site16 site36 chunks decoder 36 (0x864e#16)
curve_site16 site37 chunks decoder 37 (0x0094#16)
curve_site32 site38 chunks decoder 38 (0x082000ef#32)
curve_site16 site39 chunks decoder 39 (0x6286#16)
curve_site16 site40 chunks decoder 40 (0xf016#16)
curve_site16 site41 chunks decoder 41 (0x62a6#16)
curve_site16 site42 chunks decoder 42 (0xf416#16)
curve_site16 site43 chunks decoder 43 (0x62c6#16)
curve_site16 site44 chunks decoder 44 (0xf816#16)
curve_site16 site45 chunks decoder 45 (0x62e6#16)
curve_site16 site46 chunks decoder 46 (0xfc16#16)
curve_site32 site47 chunks decoder 47 (0x006a5293#32)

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

curve_site16 site48 chunks decoder 48 (0x028e#16)
curve_site16 site49 chunks decoder 49 (0x92ca#16)
curve_site32 site50 chunks decoder 50 (0x0002b283#32)
curve_site32 site51 chunks decoder 51 (0x0142d2b3#32)
curve_site32 site52 chunks decoder 52 (0x0012f293#32)
curve_site32 site53 chunks decoder 53 (0x00028863#32)
curve_site16 site54 chunks decoder 54 (0x0088#16)
curve_site16 site55 chunks decoder 55 (0x858a#16)
curve_site16 site56 chunks decoder 56 (0x864e#16)
curve_site16 site57 chunks decoder 57 (0x1014#16)
curve_site32 site58 chunks decoder 58 (0x04e000ef#32)
curve_site16 site59 chunks decoder 59 (0x1a7d#16)
curve_site32 site60 chunks decoder 60 (0xfa0a5fe3#32)
curve_site16 site61 chunks decoder 61 (0x7282#16)
curve_site32 site62 chunks decoder 62 (0x0054b023#32)
curve_site16 site63 chunks decoder 63 (0x72a2#16)
curve_site32 site64 chunks decoder 64 (0x0054b423#32)
curve_site16 site65 chunks decoder 65 (0x72c2#16)
curve_site32 site66 chunks decoder 66 (0x0054b823#32)
curve_site16 site67 chunks decoder 67 (0x72e2#16)
curve_site32 site68 chunks decoder 68 (0x0054bc23#32)
curve_site16 site69 chunks decoder 69 (0x4501#16)
curve_site16 site70 chunks decoder 70 (0x7086#16)
curve_site16 site71 chunks decoder 71 (0x7426#16)
curve_site16 site72 chunks decoder 72 (0x74c6#16)
curve_site16 site73 chunks decoder 73 (0x7966#16)
curve_site16 site74 chunks decoder 74 (0x698a#16)
curve_site16 site75 chunks decoder 75 (0x6a2a#16)
curve_site16 site76 chunks decoder 76 (0x6aca#16)
curve_site16 site77 chunks decoder 77 (0x6b6a#16)
curve_site16 site78 chunks decoder 78 (0x7b8a#16)
curve_site16 site79 chunks decoder 79 (0x7c2a#16)
curve_site16 site80 chunks decoder 80 (0x7cca#16)
curve_site16 site81 chunks decoder 81 (0x7d6a#16)
curve_site16 site82 chunks decoder 82 (0x6d8e#16)
curve_site16 site83 chunks decoder 83 (0x6169#16)
curve_site16 site84 chunks decoder 84 (0x8082#16)

private def sites1 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84]

private theorem part1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites1) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private def indexes := sites0 ++ sites1

theorem checked : Body chunks decoder := by
  have packed : chunks.all (fun b =>
      @decide (ChunkPacked b) (by unfold ChunkPacked; infer_instance)) = true := by decide +kernel
  have valid : chunks.all (fun b => (decoder b).any allowedOp) = true := by decide +kernel
  refine ⟨fun b h => @of_decide_eq_true (ChunkPacked b) (by unfold ChunkPacked; infer_instance)
    (List.all_eq_true.mp packed b h), List.all_eq_true.mp valid, ?_⟩
  have cover : List.range chunks.length = indexes := by decide +kernel
  intro m profile i h
  have hit : i ∈ indexes := cover ▸ List.mem_range.mpr h
  simp only [indexes,List.mem_append] at hit
  rcases hit with h0 | h1
  · exact part0 m profile i h0
  · exact part1 m profile i h1

end Discv5.IDSign.RISCV64.Linux.Power
