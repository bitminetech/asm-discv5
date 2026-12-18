import Proofs.Discv5DeriveKeysRISCV64Access
import Proofs.Discv5DeriveKeysOutcome

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)

variable {s t : CPU}

structure ReadyToLeave (s t : CPU) : Prop where
  pc : t.pc = s.pc + 302#64
  stack : t.reg 2 = frameSP s
  spills : Saved s t.mem
  outcome : Outcome (buffers s) (Discv5.DeriveKeys.RISCV64.stack s) s.mem t.mem (t.reg 10)
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4

structure Completed (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  stack : t.reg 2 = s.reg 2
  registers : ∀ r ∈ savedRegs, t.reg r = s.reg r
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4
  outcome : Outcome (buffers s) (Discv5.DeriveKeys.RISCV64.stack s) s.mem t.mem (t.reg 10)

theorem ReadyToLeave.finish (h : ReadyToLeave s t)
    (link : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    Completed s (exitState t) := by
  obtain ⟨pc, sp, regs, gp, tp, code, mem⟩ :=
    restore_abi h.stack h.spills link h.gp h.tp
  refine ⟨pc, sp, regs, gp, tp, ?_⟩
  rw [code, mem]
  exact h.outcome

theorem Resumed.rejected (e : Resumed s t) (bad : ecdhStatus (inputs s) ≠ 0)
    (gp : t.reg 3 = s.reg 3) (tp : t.reg 4 = s.reg 4) :
    ReadyToLeave s (statusRoute t) := by
  have no := e.payload
  rw [if_neg bad] at no
  have reject : t.reg 10 ≠ 0#64 := mt e.accepted.mp bad
  rw [status_effect, if_neg reject]
  refine ⟨?_, ?_, e.spills, Outcome.rejected no ?_ e.outside, ?_, ?_⟩
  · change t.pc + 226#64 = _
    rw [e.pc, BitVec.add_assoc]
    rfl
  all_goals simp (config := {decide := true}) [reg_put, reg_advance]
  · exact e.stack
  · exact gp
  · exact tp

end Discv5.DeriveKeys.RISCV64
