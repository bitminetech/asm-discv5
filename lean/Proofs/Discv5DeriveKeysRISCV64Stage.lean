import Proofs.Discv5DeriveKeysRISCV64Active

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)

variable {s t u : CPU} {layout : LinkLayout}

theorem Active.spillKeep (h : Active s t) (m : Arm64.Memory)
    (same : ∀ p, 752 ≤ (p - workspace s).toNat →
      m.cells p = t.mem.cells p) :
    Saved s m := by
  apply h.spills.keep
  apply Retains.ofOutside (by decide)
  intro p low high
  apply same
  unfold workspace; bv_omega

theorem Layout.outsideWork (h : Layout s) {p : Address} (away : ¬ (stack s).Contains p) :
    752 ≤ (p - workspace s).toNat := by
  have outside := h.frameOutside away
  unfold workspace
  bv_omega

theorem Prepared.address {b : Setup} (op : Prepared b t u)
    (start : t.pc = s.pc + BitVec.ofNat 64 b.offset) :
    u.pc = s.pc + BitVec.ofNat 64 b.edge.offset := by
  rw [op.pc, start, BitVec.add_assoc, ← BitVec.ofNat_add, b.length_eq]

theorem Prepared.holds {b : Setup} (op : Prepared b t u) (h : Active s t) :
    u.reg 19 = (buffers s).challenge ∧ u.reg 20 = (buffers s).ids ∧
    u.reg 21 = (buffers s).keys := by
  have same := op.held
  simp only [Prod.mk.injEq] at same
  exact ⟨same.2.2.1.trans h.challenge, same.2.2.2.1.trans h.ids,
    same.2.2.2.2.trans h.destination⟩

theorem Prepared.forward {b : Setup} (op : Prepared b t u) : Forward t.mem u.mem := by
  have step := b.stage.forward t.mem (work t)
  cases b <;> simpa only [op.memory, Setup.stage, Setup.memory, work, Stage.update,
    putHeader, Crypto.RISCV64.Width.store, BitVec.add_assoc, BitVec.reduceAdd] using step

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem Setup.platform (b : Setup) (t : CPU) :
    (b.prepare t).reg 3 = t.reg 3 ∧ (b.prepare t).reg 4 = t.reg 4 := by
  cases b <;> simp (config := {decide := true})
    [Setup.prepare, Setup.code, saltCode, extractCode, labelCode, idsCode, expandCode,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write]

structure Staged (b : Setup) (s t u : CPU) : Prop where
  active : Active s u
  pc : u.pc = s.pc + BitVec.ofNat 64 b.edge.offset
  prepared : Prepared b t u
  fields : Updated b.stage t.mem u.mem (workspace s)

theorem Active.stage (h : Active s t) (initial : Admitted layout s) (b : Setup)
    (start : t.pc = s.pc + BitVec.ofNat 64 b.offset) :
    Staged b s t (b.prepare t) := by
  have op := b.effect t
  have pos : work (b.prepare t) = workspace s := by
    simp only [work, workspace, op.stack, h.stack]
  have data := op.metadata
  rw [pos] at data
  obtain ⟨c, i, d⟩ := op.holds h
  have same (p : Address) (away : 752 ≤ (p - workspace s).toNat) :
      (b.prepare t).mem.cells p = t.mem.cells p :=
    data.unchanged p (fun hit => Nat.not_lt.mpr away (b.stage.contained _ hit))
  refine ⟨⟨op.stack.trans h.stack, c, i, d, h.spillKeep _ same, ?_,
    (b.platform t).1.trans h.gp, (b.platform t).2.trans h.tp,
    h.progress.trans (.ofForward op.forward)⟩, op.address start, op, data⟩
  intro p away
  exact (same p (initial.geometry.outsideWork away)).trans (h.outside p away)

end Discv5.DeriveKeys.RISCV64
