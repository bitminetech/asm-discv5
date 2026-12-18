import Proofs.Discv5DeriveKeysRISCV64Reject

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)

variable {s t u : CPU} {layout : LinkLayout}

structure Active (s t : CPU) : Prop where
  stack : t.reg 2 = frameSP s
  challenge : t.reg 19 = (buffers s).challenge
  ids : t.reg 20 = (buffers s).ids
  destination : t.reg 21 = (buffers s).keys
  spills : Saved s t.mem
  outside : ∀ a, ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains a →
    t.mem.cells a = s.mem.cells a
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4
  progress : AccessFrame s.mem t.mem

theorem Active.work_eq (h : Active s t) : Discv5.DeriveKeys.RISCV64.work t = workspace s := by
  simp only [Discv5.DeriveKeys.RISCV64.work, workspace, h.stack]

theorem Active.reads (h : Active s t) (ok : Layout s) :
    Reads t.mem (buffers s) (inputs s) :=
  ((buffers s).reads s.mem).keep ok.buffersValid (fun a away _ => h.outside a away)

theorem Admitted.accept (h : Admitted layout s) {events}
    (run : AtReturn layout s t events) (ok : ecdhStatus (inputs s) = 0) :
    Active s (statusRoute t) ∧
    (statusRoute t).pc = s.pc + BitVec.ofNat 64 Setup.salt.offset ∧
    (statusRoute t).mem = t.mem := by
  have e := h.resume run
  have yes : t.reg 10 = 0#64 := e.accepted.mpr ok
  have progress : AccessFrame s.mem t.mem := h.opened.progress run
  rw [status_effect, if_pos yes]
  refine ⟨⟨e.stack, e.challenge, e.ids, e.destination, e.spills, e.outside,
    resumed_platform run 3 (.inl rfl), resumed_platform run 4 (.inr rfl), progress⟩, ?_, rfl⟩
  change t.pc + 2#64 = _
  rw [e.pc, BitVec.add_assoc]
  rfl

end Discv5.DeriveKeys.RISCV64
