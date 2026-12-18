import Proofs.Discv5DeriveKeysARM64Active

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {s t u : State} {layout : LinkLayout}

theorem Active.spillKeep (h : Active s t) (m : Arm64.Memory)
    (same : ∀ p, 752 ≤ (p - workspace s).toNat →
      m.cells p = t.mem.cells p) :
    Saved s m := by
  apply h.spills.keep
  apply Retains.ofOutside (by decide)
  intro p low high
  apply same
  exact low

theorem Layout.outsideWork (h : Layout s) {p : Address} (away : ¬ (stack s).Contains p) :
    752 ≤ (p - workspace s).toNat := by
  have outside := h.frameOutside away
  unfold workspace
  omega

theorem Prepared.address {b : Setup} (op : Prepared b t u)
    (start : t.pc = s.pc + BitVec.ofNat 64 b.offset) :
    u.pc = s.pc + BitVec.ofNat 64 b.edge.offset := by
  rw [op.pc, start, BitVec.add_assoc, ← BitVec.ofNat_add, b.length_eq]

theorem Prepared.holds {b : Setup} (op : Prepared b t u) (h : Active s t) :
    u.readReg64 .x21 = (buffers s).challenge ∧ u.readReg64 .x22 = (buffers s).ids ∧
    u.readReg64 .x23 = (buffers s).keys := by
  have same := op.held
  simp only [Prod.mk.injEq] at same
  exact ⟨same.2.2.1.trans h.challenge, same.2.2.2.1.trans h.ids,
    same.2.2.2.2.trans h.destination⟩

theorem Prepared.forward {b : Setup} (op : Prepared b t u) : Forward t.mem u.mem := by
  have step := b.stage.forward t.mem (work t)
  cases b <;> simpa only [op.memory, Setup.stage, Setup.memory, work, Stage.update,
    putHeader, BitVec.add_assoc, BitVec.reduceAdd] using step

structure Staged (b : Setup) (s t u : State) : Prop where
  active : Active s u
  pc : u.pc = s.pc + BitVec.ofNat 64 b.edge.offset
  prepared : Prepared b t u
  fields : Updated b.stage t.mem u.mem (workspace s)

theorem Active.stage (h : Active s t) (initial : Admitted layout s) (b : Setup)
    (start : t.pc = s.pc + BitVec.ofNat 64 b.offset) :
    Staged b s t (b.prepare t) := by
  have op := initial.grants.prepare initial.geometry h.stack h.progress b
  have pos : work (b.prepare t) = workspace s := by
    simp only [work, workspace, op.stack, h.stack]
  have data := op.metadata
  rw [pos] at data
  obtain ⟨c, i, d⟩ := op.holds h
  have same (p : Address) (away : 752 ≤ (p - workspace s).toNat) :
      (b.prepare t).mem.cells p = t.mem.cells p :=
    data.unchanged p (fun hit => Nat.not_lt.mpr away (b.stage.contained _ hit))
  refine ⟨⟨op.stack.trans h.stack, c, i, d, h.spillKeep _ same, ?_,
    op.live.trans h.live, h.progress.trans op.forward⟩, op.address start, op, data⟩
  intro p away
  exact (same p (initial.geometry.outsideWork away)).trans (h.outside p away)

end Discv5.DeriveKeys.ARM64
