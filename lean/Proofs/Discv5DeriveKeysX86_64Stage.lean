import Proofs.Discv5DeriveKeysX86_64Active

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Authority)

variable {s t u : Cpu} {layout : LinkLayout} {a : Authority}

theorem Active.spillKeep (h : Active s t) (m : Mem)
    (same : ∀ p, 752 ≤ (p - workspace s).toNat →
      (byteView m).cells p = (byteView t.mem).cells p) :
    Saved s m := by
  apply h.spills.keep
  apply Retains.ofOutside (by decide)
  intro p low high
  apply same
  exact Nat.le_trans (by decide) low

theorem Layout.outsideWork (h : Layout s) {p : Address} (away : ¬ (stack s).Contains p) :
    752 ≤ (p - workspace s).toNat := by
  have outside := h.frameOutside away
  unfold workspace
  omega

theorem Prepared.address {b : Setup} (op : Prepared b t u)
    (start : t.rip = s.rip + BitVec.ofNat 64 b.offset) :
    u.rip = s.rip + BitVec.ofNat 64 b.edge.offset := by
  rw [op.pc, start, BitVec.add_assoc, ← BitVec.ofNat_add, b.length_eq]

theorem Prepared.holds {b : Setup} (op : Prepared b t u) (h : Active s t) :
    u.regs.get .r12 = (buffers s).challenge ∧ u.regs.get .r13 = (buffers s).ids ∧
    u.regs.get .r14 = (buffers s).keys := by
  have same := op.held
  simp only [Prod.mk.injEq] at same
  exact ⟨same.2.2.1.trans h.challenge, same.2.2.2.1.trans h.ids,
    same.2.2.2.2.trans h.destination⟩

structure Staged (b : Setup) (s t u : Cpu) : Prop where
  active : Active s u
  pc : u.rip = s.rip + BitVec.ofNat 64 b.edge.offset
  prepared : Prepared b t u
  fields : Updated b.stage (byteView t.mem) (byteView u.mem) (workspace s)

theorem Active.stage (h : Active s t) (initial : Admitted layout s a) (b : Setup)
    (start : t.rip = s.rip + BitVec.ofNat 64 b.offset) :
    Staged b s t (b.prepare t) := by
  have op := b.effect t h.live
  have pos : work (b.prepare t) = workspace s := by
    simp only [work, workspace, op.stack, h.stack]
  have data := op.metadata
  rw [pos] at data
  obtain ⟨c, i, d⟩ := op.holds h
  have same (p : Address) (away : 752 ≤ (p - workspace s).toNat) :
      (byteView (b.prepare t).mem).cells p = (byteView t.mem).cells p :=
    data.unchanged p (fun hit => Nat.not_lt.mpr away (b.stage.contained _ hit))
  refine ⟨⟨op.stack.trans h.stack, c, i, d, h.spillKeep _ same, ?_,
    op.live, ?_⟩, op.address start, op, data⟩
  · intro p away
    exact (same p (initial.geometry.outsideWork away)).trans (h.outside p away)
  · exact (direction_eq (path_platform (s := t) (b.checked layout) op.live)).trans h.direction

end Discv5.DeriveKeys.X86_64
