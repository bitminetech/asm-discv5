import ImportedProofs.Secp256k1Sign.LinuxBody
import Proofs.Secp256k1PointAffine.RISCVLinked

namespace Discv5.IDSign.RISCV64.Linux.Affine
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev chunks := (Crypto.Secp256k1.PointAffine.RISCV64.imagesAt 0).bytes .wrapper
private abbrev decoder := (Crypto.Secp256k1.PointAffine.RISCV64.imagesAt 0).decoder .wrapper

curve_site16 site0 chunks decoder 0 (0x7135#16)
curve_site16 site1 chunks decoder 1 (0xf086#16)
curve_site16 site2 chunks decoder 2 (0xf4a2#16)
curve_site16 site3 chunks decoder 3 (0xf8a6#16)
curve_site16 site4 chunks decoder 4 (0xfcca#16)
curve_site16 site5 chunks decoder 5 (0xe14e#16)
curve_site16 site6 chunks decoder 6 (0xe552#16)
curve_site16 site7 chunks decoder 7 (0xe956#16)
curve_site16 site8 chunks decoder 8 (0x84ae#16)
curve_site16 site9 chunks decoder 9 (0x892a#16)
curve_site32 site10 chunks decoder 10 (0x00000a97#32)
curve_site32 site11 chunks decoder 11 (0x794a8a93#32)
curve_site16 site12 chunks decoder 12 (0x4285#16)
curve_site16 site13 chunks decoder 13 (0xf016#16)
curve_site16 site14 chunks decoder 14 (0xf402#16)
curve_site16 site15 chunks decoder 15 (0xf802#16)
curve_site16 site16 chunks decoder 16 (0xfc02#16)
curve_site32 site17 chunks decoder 17 (0x04090513#32)
curve_site32 site18 chunks decoder 18 (0x00001597#32)
curve_site32 site19 chunks decoder 19 (0x8ce58593#32)
curve_site16 site20 chunks decoder 20 (0x8656#16)
curve_site16 site21 chunks decoder 21 (0x868a#16)
curve_site32 site22 chunks decoder 22 (0x04a000ef#32)
curve_site16 site23 chunks decoder 23 (0x850a#16)
curve_site16 site24 chunks decoder 24 (0x100c#16)
curve_site16 site25 chunks decoder 25 (0x8656#16)
curve_site16 site26 chunks decoder 26 (0x0094#16)
curve_site32 site27 chunks decoder 27 (0x11e000ef#32)
curve_site16 site28 chunks decoder 28 (0x854a#16)
curve_site16 site29 chunks decoder 29 (0x008c#16)
curve_site16 site30 chunks decoder 30 (0x8656#16)
curve_site16 site31 chunks decoder 31 (0x86a6#16)
curve_site32 site32 chunks decoder 32 (0x112000ef#32)
curve_site32 site33 chunks decoder 33 (0x02090513#32)
curve_site16 site34 chunks decoder 34 (0x008c#16)
curve_site16 site35 chunks decoder 35 (0x8656#16)
curve_site32 site36 chunks decoder 36 (0x02048693#32)
curve_site32 site37 chunks decoder 37 (0x102000ef#32)
curve_site16 site38 chunks decoder 38 (0x7086#16)
curve_site16 site39 chunks decoder 39 (0x7426#16)
curve_site16 site40 chunks decoder 40 (0x74c6#16)
curve_site16 site41 chunks decoder 41 (0x7966#16)
curve_site16 site42 chunks decoder 42 (0x698a#16)
curve_site16 site43 chunks decoder 43 (0x6a2a#16)
curve_site16 site44 chunks decoder 44 (0x6aca#16)
curve_site16 site45 chunks decoder 45 (0x610d#16)
curve_site16 site46 chunks decoder 46 (0x8082#16)

private def sites0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]

private theorem part0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i ∈ sites0) : ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  simp only [sites0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private def indexes := sites0

theorem checked : Body chunks decoder := by
  have packed : chunks.all (fun b =>
      @decide (ChunkPacked b) (by unfold ChunkPacked; infer_instance)) = true := by decide +kernel
  have valid : chunks.all (fun b => (decoder b).any allowedOp) = true := by decide +kernel
  refine ⟨fun b h => @of_decide_eq_true (ChunkPacked b) (by unfold ChunkPacked; infer_instance)
    (List.all_eq_true.mp packed b h), List.all_eq_true.mp valid, ?_⟩
  have cover : List.range chunks.length = indexes := by decide +kernel
  intro m profile i h
  have hit : i ∈ indexes := cover ▸ List.mem_range.mpr h
  exact part0 m profile i hit

end Discv5.IDSign.RISCV64.Linux.Affine
