import Proofs.Discv5DeriveKeysRISCV64CopyEntry
import Proofs.Discv5DeriveKeysBoundary
import ImportedProofs.Discv5ReseedRISCV64.PostCopy

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.RISCV64 (Entry Placement Call Kept output pointer sourcePointer count link outputBacking)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedCPU projectedMemory
  projected_registers projected_read projected_permissions projected_permissions_rwx
  copy_preserved_cell copy_output_cell)

variable {s u : CPU} {piece : Piece} {layout : TranslatedMemory}
  {p : Placement} {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}

def destinationView (layout : TranslatedMemory) (r : Region) : TranslatedMemory :=
  {layout with observed := r.Contains}

noncomputable def copyResult (layout : TranslatedMemory) (piece : Piece) (s u : CPU)
    (out : RegisterMachine) : CPU :=
  projectedCPU out (projectedMemory (destinationView layout (piece.dst (workspace s))) out u.mem)

theorem projected_progress (layout : TranslatedMemory) (out : RegisterMachine) (mem : Memory) :
    AccessFrame mem (projectedMemory layout out mem) := by
  refine ⟨projected_permissions_rwx _ _ _, ?_⟩
  intro a read
  have rule (m : Memory) : m.isLazyFree a = (m.rawPerm a).any Arm64.Perm.lazyFree := by
    cases eq : m.cells a with
    | none => simp [Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, eq]
    | some pair =>
      rcases pair with ⟨perm, _⟩
      cases perm <;> simp [Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, eq]
  simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    rule, projected_permissions, projected_permissions_rwx] using read

theorem projected_outside {r : Region} {mem : Memory} {a : Addr} (outside : ¬ r.Contains a) :
    (projectedMemory (destinationView layout r) out mem).cells a = mem.cells a := by
  classical
  simp only [projectedMemory, destinationView, if_neg outside]

structure CopyMapping (layout : TranslatedMemory) (p : Placement) (piece : Piece) (s : CPU) : Prop where
  mapping : ∀ a, p.physical a = layout.backing a
  code : ∀ a, (copyRegion s).Contains a → layout.observed a
  source : ∀ a, (piece.src (buffers s) (protocol s)).Contains a → layout.observed a
  destination : ∀ a, (piece.dst (workspace s)).Contains a → layout.observed a
  unique : ∀ a b, layout.observed a → (piece.dst (workspace s)).Contains b →
    layout.backing a = layout.backing b → a = b
  link : p.executable (resumePC piece s)

theorem CopySite.project (e : CopySite piece s u) (h : Layout s) (image : CopyImage s)
    (view : VirtualState layout m u) (grant : CopyMapping layout p piece s)
    (entry : Entry p (copyBase s) m) (run : Call (copyBase s) m out events) :
    let t := copyResult layout piece s u out
    VirtualState layout out t ∧ AccessFrame u.mem t.mem ∧
    piece.Transferred u.mem t.mem (workspace s) (inputs s) := by
  obtain ⟨dst, src, len, _⟩ := e.registers view
  have n : (output m).size = piece.size := len
  have hit (i : Nat) (inside : i < piece.size) :
      (piece.dst (workspace s)).Contains (pointer m + BitVec.ofNat 64 i) := by
    rw [dst]
    exact caller_region_contains_offset _ (h.target piece) i inside
  have observed (i : Nat) (inside : i < piece.size) :
      layout.observed (sourcePointer m + BitVec.ofNat 64 i) := by
    rw [src]
    exact grant.source _ (caller_region_contains_offset _
      (piece.valid h.buffersValid image.label.valid) i inside)
  refine ⟨⟨projected_registers entry run view.regs _, ?_⟩, projected_progress _ _ _,
    Piece.Transferred.ofBytes _ (e.input_bytes h image.label) ?_ (fun _ away => projected_outside away)⟩
  · intro a seen
    by_cases inside : (piece.dst (workspace s)).Contains a
    · exact (projected_read (layout := destinationView layout (piece.dst (workspace s))) inside).symm
    · have away : ¬ outputBacking p m (layout.backing a).toNat := by
        rintro ⟨j, fit, same⟩
        rw [grant.mapping] at same
        have dest := hit j (by omega)
        exact inside ((grant.unique a _ seen dest (BitVec.eq_of_toNat_eq same)).symm ▸ dest)
      have stable := copy_preserved_cell entry run view a away
      rw [projected_read seen] at stable
      change _ = (projectedMemory _ _ _).read8 a
      rw [Arm64.Memory.read8, projected_outside inside]
      exact stable
  · intro i fit
    have dest := hit i fit
    have same := copy_output_cell entry run view grant.mapping i (by omega)
      (grant.destination _ dest) (observed i fit)
    rw [projected_read (grant.destination _ dest), src] at same
    rw [← dst]
    exact (projected_read (layout := destinationView layout (piece.dst (workspace s))) dest).trans same

end Discv5.DeriveKeys.RISCV64
