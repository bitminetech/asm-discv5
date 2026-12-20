import ImportedProofs.Secp256k1Sign.LinuxFieldMul
import Proofs.Secp256k1PointAffine.RISCVLinked

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (Op)
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem Body.transfer {chunks : List (Array UInt8)} {f g : Array UInt8 → Option Op}
    (h : Body chunks f) (same : chunks.all (fun b => decide (f b = g b)) = true) :
    Body chunks g := by
  have eq (b) (hb : b ∈ chunks) := of_decide_eq_true (List.all_eq_true.mp same b hb)
  refine ⟨h.packed, ?_, ?_⟩
  · intro b hb
    rw [← eq b hb]
    exact h.valid b hb
  · intro m profile i hi
    have mem : chunks[i]! ∈ chunks := by
      rw [getElem!_pos chunks i hi]
      exact List.getElem_mem hi
    obtain ⟨w, ast, op, decode, projection, opEq⟩ := h.decoded m profile i hi
    exact ⟨w, ast, op, decode, projection, (eq _ mem).symm.trans opEq⟩

/-- The affine and point routines use distinct projections of the same
    multiplication body. They agree on every instruction in that body. -/
theorem Product.checked :
    Body ((Crypto.Secp256k1.PointAffine.RISCV64.imagesAt 0).bytes (.leaf .multiply))
      ((Crypto.Secp256k1.PointAffine.RISCV64.imagesAt 0).decoder (.leaf .multiply)) :=
  Body.transfer FieldMul.checked (by decide +kernel)

end Discv5.IDSign.RISCV64.Linux
