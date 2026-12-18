import Proofs.Discv5DeriveKeysRISCV64CopySite

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.RISCV64 (imageBytes)

variable {s u : CPU} {piece : Piece}

theorem Layout.copyInside (h : Layout s) (copy : Piece) (p : Address)
    (hit : (copy.dst (workspace s)).Contains p) : (stack s).Contains p :=
  h.workInside copy.offset copy.size copy.fits p hit

theorem return_outside (s : CPU) (copy : Piece) :
    ¬ (copyRegion s).Contains (resumePC copy s) := by
  intro hit
  have d := Piece.delta hit
  have delta (x y z : Address) : x + y - (x + z) = y - z := by bv_omega
  simp only [copyRegion, copyBase, resumePC, delta] at d
  cases copy <;> revert d <;> decide +kernel

theorem Layout.copyAlignment (h : Layout s) :
    (frameSP s).toNat % 16 = 0 := by
  have room := h.room
  have aligned := h.aligned
  unfold frameSP
  simp [BitVec.toNat_sub] at room aligned ⊢
  omega

structure CopyImage (s : CPU) : Prop where
  label : Literal s
  valid : (copyRegion s).Valid
  separate : (stack s).Disjoint (copyRegion s)
  loaded : ∀ i : Fin imageBytes.length,
    s.mem.read8 (copyBase s + BitVec.ofNat 64 i.val) = imageBytes[i.val]
  aligned : (copyBase s).toNat % 4 = 0
  even : ∀ copy, Sail.BitVec.access (resumePC copy s) 0 = 0#1

theorem CopySite.loaded (e : CopySite piece s u) (image : CopyImage s) :
    ∀ i : Fin imageBytes.length,
      u.mem.read8 (copyBase s + BitVec.ofNat 64 i.val) = imageBytes[i.val] := by
  intro i
  have hit := caller_region_contains_offset _ image.valid i.val i.isLt
  have eq := Crypto.ARM64.Imported.read8_of_cell _ (e.outside _ (fun hs =>
    image.separate _ ⟨hs, hit⟩))
  exact eq.trans (image.loaded i)

end Discv5.DeriveKeys.RISCV64
