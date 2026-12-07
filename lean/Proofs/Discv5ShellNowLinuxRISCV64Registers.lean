import Models.Discv5ShellNowLinuxRISCV64Registers
import Proofs.Discv5ShellNowLinuxRISCV64Trap

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

set_option linter.unusedSimpArgs false

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (before : Kept a b) (after : Kept b c) : Kept a c :=
  ⟨fun r h => (after.registers r h).trans (before.registers r h), after.tags.trans before.tags,
    after.output.trans before.output, after.counter.trans before.counter, after.choice.trans before.choice⟩

theorem put_keeps (s : Machine) (r : Register) (v : RegisterType r) (scratch : volatile r = true) :
    Kept s (put s r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro q h
  apply read_put_other
  intro equal
  subst q
  rw [scratch] at h
  contradiction

theorem putPC_agrees {s : Machine} {rf : Registers} (same : agrees s rf) (v : Address) :
    agrees (put s .PC v) rf := by
  intro r
  have known := same r
  cases r
  · exact known
  all_goals
    simp only [GPR.read] at known ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact known

theorem putNext_agrees {s : Machine} {rf : Registers} (same : agrees s rf) (v : Address) :
    agrees (put s .nextPC v) rf := by
  intro r
  have known := same r
  cases r
  · exact known
  all_goals
    simp only [GPR.read] at known ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact known

theorem GPR.run_read (s : Machine) (r : GPR) (v : Address) (h : r.read s = some v) :
    (rX_bits (.Regidx r.number)).run s = .ok v s := by
  cases r
  · have same : (0#64) = v := Option.some.inj h
    subst v
    rfl
  case ra =>
    have value : s.regs.get? .x1 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x1 v value]
  case t0 =>
    have value : s.regs.get? .x5 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x5 v value]
  case t1 =>
    have value : s.regs.get? .x6 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x6 v value]
  case t2 =>
    have value : s.regs.get? .x7 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x7 v value]
  case stack =>
    have value : s.regs.get? .x2 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x2 v value]
  case a7 =>
    have value : s.regs.get? .x17 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x17 v value]
  case a0 =>
    have value : s.regs.get? .x10 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x10 v value]
  case a1 =>
    have value : s.regs.get? .x11 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x11 v value]
theorem GPR.run_write (s : Machine) (r : GPR) (v : Address) :
    (wX_bits (.Regidx r.number) v).run s = .ok () (r.write s v) := by
  cases r <;> rfl

theorem GPR.mem_write (s : Machine) (r : GPR) (v : Address) :
    (r.write s v).mem = s.mem := by cases r <;> rfl

theorem GPR.next_write (s : Machine) (r : GPR) (v : Address) :
    (r.write s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.write_keeps (s : Machine) (r : GPR) (v : Address) (permit : r ≠ .ra) :
    Kept s (r.write s v) := by
  cases r
  · exact Kept.refl _
  · exact (permit rfl).elim
  all_goals apply put_keeps <;> decide

theorem agrees_write {s : Machine} {rf : Registers} (live : agrees s rf) (r : GPR) (v : Address) :
    agrees (r.write s v) (setReg rf r v) := by
  intro i
  have old := live i
  by_cases same : i = r
  · subst i
    cases r
    · exact live .zero
    · exact read_put s .x1 v
    · exact read_put s .x5 v
    · exact read_put s .x6 v
    · exact read_put s .x7 v
    · exact read_put s .x2 v
    · exact read_put s .x17 v
    · exact read_put s .x10 v
    · exact read_put s .x11 v
  · have result : setReg rf r v i = rf i := by simp [setReg, same]
    rw [result]
    cases r <;> cases i
    all_goals
      first
      | exact (same rfl).elim
      | exact old
      | simp only [GPR.read, GPR.write] at old ⊢
        rw [read_put_other _ _ _ _ (by decide)]
        exact old

end Discv5.ShellNow.LinuxRISCV64
