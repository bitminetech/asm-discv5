import Models.Discv5ShellReceiveRISCV64LinuxRegisters
import Proofs.RISCV64LinuxRAM

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

set_option linter.unusedSimpArgs false in
theorem GPR.runRead (s : Machine) (g : GPR) (value : Address)
    (known : g.read s = some value) : (rX_bits (r g.number)).run s = .ok value s := by
  cases g
  · cases Option.some.inj known
    rfl
  all_goals simp only [GPR.read] at known
  all_goals
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ known]

theorem GPR.runWrite (s : Machine) (g : GPR) (value : Address) :
    (wX_bits (r g.number) value).run s = .ok () (g.write s value) := by
  cases g <;> rfl

theorem GPR.writeMemory (s : Machine) (g : GPR) (value : Address) :
    (g.write s value).mem = s.mem := by cases g <;> rfl

theorem GPR.writeNext (s : Machine) (g : GPR) (value : Address) :
    (g.write s value).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases g
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.readAfterNext (s : Machine) (g : GPR) (value : Address) :
    g.read (put s .nextPC value) = g.read s := by
  cases g
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.readAfterPC (s : Machine) (g : GPR) (value : Address) :
    g.read (put s .PC value) = g.read s := by
  cases g
  · rfl
  all_goals apply read_put_other <;> decide

theorem agreesNext {s : Machine} {rf : Registers} (known : agrees s rf) (pc : Address) :
    agrees (put s .nextPC pc) rf := fun g => (g.readAfterNext s pc).trans (known g)

theorem agreesPC {s : Machine} {rf : Registers} (known : agrees s rf) (pc : Address) :
    agrees (put s .PC pc) rf := fun g => (g.readAfterPC s pc).trans (known g)

theorem agreesWrite {s : Machine} {rf : Registers} (known : agrees s rf)
    (dst : GPR) (value : Address) : agrees (dst.write s value) (update rf dst value) := by
  intro g
  by_cases equal : g = dst
  · subst g
    cases dst
    · exact known .zero
    all_goals
      change _ = some (update rf _ value _)
      simp only [update, true_and]
      rw [if_pos (by decide)]
      exact read_put _ _ _
  · rw [show update rf dst value g = rf g by simp [update, equal]]
    have old := known g
    cases g <;> cases dst
    all_goals first
    | exact (equal rfl).elim
    | exact old
    | exact (read_put_other _ _ _ _ (by decide)).trans old

end Discv5.ShellReceive.RISCV64.Linux
