import Proofs.Discv5DeriveKeysARM64CopySite

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Arm64 (Memory)
open Crypto.ARM64.Imported (CellsOnRange readSized_cells_eq canExec_cells_eq)
open Crypto.AES128GCMAE.ARM64 (Readable)

variable {s u : State} {piece : Piece}

theorem Layout.copyInside (h : Layout s) (copy : Piece) (p : Address)
    (hit : (copy.dst (workspace s)).Contains p) : (stack s).Contains p :=
  h.workInside copy.offset copy.size copy.fits p hit

theorem return_outside (s : State) (copy : Piece) :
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
  simp [BitVec.toNat_sub]
  omega

structure CopyImage (s : State) : Prop where
  label : Literal s
  valid : (copyRegion s).Valid
  separate : (stack s).Disjoint (copyRegion s)
  loaded : Discv5.Copy.ARM64.ImageLoaded (copyBase s) s.mem
  read : Readable s.mem ⟨protocol s, 26⟩
  aligned : ∀ copy, (resumePC copy s).toNat % 4 = 0
  executable : ∀ copy, s.mem.canExec (resumePC copy s) 4 = true

theorem CopySite.loaded (e : CopySite piece s u) (image : CopyImage s) :
    Discv5.Copy.ARM64.ImageLoaded u.pc u.mem := by
  rw [e.pc]
  intro i
  obtain ⟨aligned, exec, word⟩ := image.loaded i
  let p := copyBase s + BitVec.ofNat 64 (4 * i.val)
  have cells : CellsOnRange u.mem s.mem p 4 := by
    intro j fit
    apply e.outside
    intro inside
    apply image.separate _
    refine ⟨inside, ?_⟩
    have hit := caller_region_contains_offset (copyRegion s) image.valid (4 * i.val + j)
      (by change 4 * i.val + j < 48; omega)
    simpa only [p, copyRegion, BitVec.ofNat_add, BitVec.add_assoc] using hit
  refine ⟨aligned, (canExec_cells_eq _ _ _ _ cells).trans exec, ?_⟩
  have sameWord := congrArg (fun data : BitVec 64 => data.setWidth 32)
    (readSized_cells_eq _ _ p .W32 false cells)
  have same : u.mem.read32 p = s.mem.read32 p := by
    simpa [Memory.readSized, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      using sameWord
  exact same.trans word

end Discv5.DeriveKeys.ARM64
