import ImportedProofs.Secp256k1Sign.LinuxBody
import Proofs.Secp256k1PointMul.RISCVLinked

namespace Discv5.IDSign.RISCV64.Linux.FieldAdd
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev chunks := (Crypto.Secp256k1.PointMul.RISCV64.imagesAt 0).bytes (.add (.field .add))
private abbrev decoder := (Crypto.Secp256k1.PointMul.RISCV64.imagesAt 0).decoder (.add (.field .add))

curve_site32 site0 chunks decoder 0 (0x00053283#32)
curve_site32 site1 chunks decoder 1 (0x0005be83#32)
curve_site16 site2 chunks decoder 2 (0x92f6#16)
curve_site32 site3 chunks decoder 3 (0x01d2bf33#32)
curve_site32 site4 chunks decoder 4 (0x00853303#32)
curve_site32 site5 chunks decoder 5 (0x0085be83#32)
curve_site16 site6 chunks decoder 6 (0x9376#16)
curve_site32 site7 chunks decoder 7 (0x01d33fb3#32)
curve_site16 site8 chunks decoder 8 (0x937a#16)
curve_site32 site9 chunks decoder 9 (0x01e33f33#32)
curve_site32 site10 chunks decoder 10 (0x01ff6f33#32)
curve_site32 site11 chunks decoder 11 (0x01053383#32)
curve_site32 site12 chunks decoder 12 (0x0105be83#32)
curve_site16 site13 chunks decoder 13 (0x93f6#16)
curve_site32 site14 chunks decoder 14 (0x01d3bfb3#32)
curve_site16 site15 chunks decoder 15 (0x93fa#16)
curve_site32 site16 chunks decoder 16 (0x01e3bf33#32)
curve_site32 site17 chunks decoder 17 (0x01ff6f33#32)
curve_site32 site18 chunks decoder 18 (0x01853e03#32)
curve_site32 site19 chunks decoder 19 (0x0185be83#32)
curve_site16 site20 chunks decoder 20 (0x9e76#16)
curve_site32 site21 chunks decoder 21 (0x01de3fb3#32)
curve_site16 site22 chunks decoder 22 (0x9e7a#16)
curve_site32 site23 chunks decoder 23 (0x01ee3f33#32)
curve_site32 site24 chunks decoder 24 (0x01ff6f33#32)
curve_site32 site25 chunks decoder 25 (0x00063e83#32)
curve_site32 site26 chunks decoder 26 (0x01d2bfb3#32)
curve_site32 site27 chunks decoder 27 (0x41d28733#32)
curve_site32 site28 chunks decoder 28 (0x00863e83#32)
curve_site32 site29 chunks decoder 29 (0x01d33533#32)
curve_site32 site30 chunks decoder 30 (0x41d307b3#32)
curve_site32 site31 chunks decoder 31 (0x01f7b5b3#32)
curve_site32 site32 chunks decoder 32 (0x41f787b3#32)
curve_site32 site33 chunks decoder 33 (0x00b56fb3#32)
curve_site32 site34 chunks decoder 34 (0x01063e83#32)
curve_site32 site35 chunks decoder 35 (0x01d3b533#32)
curve_site32 site36 chunks decoder 36 (0x41d38833#32)
curve_site32 site37 chunks decoder 37 (0x01f835b3#32)
curve_site32 site38 chunks decoder 38 (0x41f80833#32)
curve_site32 site39 chunks decoder 39 (0x00b56fb3#32)
curve_site32 site40 chunks decoder 40 (0x01863e83#32)
curve_site32 site41 chunks decoder 41 (0x01de3533#32)
curve_site32 site42 chunks decoder 42 (0x41de08b3#32)
curve_site32 site43 chunks decoder 43 (0x01f8b5b3#32)
curve_site32 site44 chunks decoder 44 (0x41f888b3#32)
curve_site32 site45 chunks decoder 45 (0x00b56fb3#32)
curve_site32 site46 chunks decoder 46 (0x01ff3533#32)
curve_site16 site47 chunks decoder 47 (0x157d#16)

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

curve_site32 site48 chunks decoder 48 (0x005745b3#32)
curve_site16 site49 chunks decoder 49 (0x8de9#16)
curve_site32 site50 chunks decoder 50 (0x00b2c2b3#32)
curve_site32 site51 chunks decoder 51 (0x0067c5b3#32)
curve_site16 site52 chunks decoder 52 (0x8de9#16)
curve_site32 site53 chunks decoder 53 (0x00b34333#32)
curve_site32 site54 chunks decoder 54 (0x007845b3#32)
curve_site16 site55 chunks decoder 55 (0x8de9#16)
curve_site32 site56 chunks decoder 56 (0x00b3c3b3#32)
curve_site32 site57 chunks decoder 57 (0x01c8c5b3#32)
curve_site16 site58 chunks decoder 58 (0x8de9#16)
curve_site32 site59 chunks decoder 59 (0x00be4e33#32)
curve_site32 site60 chunks decoder 60 (0x0056b023#32)
curve_site32 site61 chunks decoder 61 (0x0066b423#32)
curve_site32 site62 chunks decoder 62 (0x0076b823#32)
curve_site32 site63 chunks decoder 63 (0x01c6bc23#32)
curve_site16 site64 chunks decoder 64 (0x4501#16)
curve_site16 site65 chunks decoder 65 (0x8082#16)

private def sites1 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65]

private theorem part1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites1) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Discv5.IDSign.RISCV64.Linux.FieldAdd
