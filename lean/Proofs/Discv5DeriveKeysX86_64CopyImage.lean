import Proofs.Discv5DeriveKeysX86_64CopySite

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (Authority)
open Crypto.P256.ModPow.X86_64 (Readable)
open Crypto.ARM64.Imported (read8_of_cell)

variable {s u : Cpu} {piece : Piece} {a : Authority}

theorem Layout.copyInside (h : Layout s) (copy : Piece) (p : Address)
    (hit : (copy.dst (workspace s)).Contains p) : (stack s).Contains p :=
  h.workInside copy.offset copy.size copy.fits p hit

theorem return_outside (s : Cpu) (copy : Piece) :
    ¬ (copyRegion s).Contains (resumePC copy s) := by
  intro hit
  have d := Piece.delta hit
  have delta (x y z : Address) : x + y - (x + z) = y - z := by bv_omega
  simp only [copyRegion, copyBase, resumePC, delta] at d
  cases copy <;> revert d <;> decide +kernel

theorem Layout.copyAlignment (h : Layout s) :
    (frameSP s - 8#64).toNat % 16 = 8 := by
  have room := h.room
  have aligned := h.aligned
  unfold frameSP
  simp [BitVec.toNat_sub]
  omega

structure CopyImage (s : Cpu) (a : Authority) : Prop where
  label : Literal s
  valid : (copyRegion s).Valid
  separate : (stack s).Disjoint (copyRegion s)
  loaded : Discv5.Copy.X86_64.ImageLoaded (copyBase s) s.mem
  read : Readable ⟨protocol s, 26⟩ a
  target : canonical (copyBase s) = true
  executable : ∀ p, (copyRegion s).Contains p → a.executable p
  resume : ∀ copy, canonical (resumePC copy s) = true ∧ a.executable (resumePC copy s)

theorem CopySite.loaded (e : CopySite piece s u) (image : CopyImage s a) :
    Discv5.Copy.X86_64.ImageLoaded u.rip u.mem := by
  rw [e.pc]
  apply Eq.trans _ image.loaded
  unfold Discv5.Copy.X86_64.memoryImage
  apply List.map_congr_left
  intro j inside
  have hit := caller_region_contains_offset _ image.valid j (List.mem_range.mp inside)
  have eq := read8_of_cell _ (e.outside _ (fun hs => image.separate _ ⟨hs, hit⟩))
  exact congrArg UInt8.ofBitVec eq

end Discv5.DeriveKeys.X86_64
