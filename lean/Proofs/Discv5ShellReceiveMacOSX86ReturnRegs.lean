import Proofs.Discv5ShellReceiveMacOSX86Stack
namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less pop_effect immediate_add return_effect continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popLength popState pop_facts pop_register_effect popRegister)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem pops_register (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨181, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n k : Nat) (nf : n ≤ 6) (kf : k < 6) :
    (popState u n).regs.get (spillRegister k) =
      if 6-k ≤ n then u.mem.readSize .q (spillAddress s (k+1)) else u.regs.get (spillRegister k) := by
  induction n with
  | zero => simp [popState, show ¬6-k ≤ 0 by omega]
  | succ n ih =>
    have props := pop_properties s u startPC startSP live n (by omega)
    change (step (popInstruction n) (popState u n)).regs.get (spillRegister k) = _
    rw [pop_register_effect _ n k (by omega) kf props.1]
    by_cases current : k = 5-n
    · rw [if_pos current, props.2.1, props.2.2.1]
      have idx : 6-n = k+1 := by omega
      have eligible : 6-k ≤ n+1 := by omega
      rw [if_pos eligible, idx]
    · simp only [current, if_false]
      rw [ih (by omega)]
      have matchCond : (6-k ≤ n) ↔ (6-k ≤ n+1) := by omega
      simp [matchCond]

theorem pops_rax (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨181, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).regs.rax = u.regs.rax := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := pop_properties s u startPC startSP live n (by omega)
    change (step (popInstruction n) (popState u n)).regs.rax = _
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, old.1,
        Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, ih (by omega)]

def returned (s u : Cpu) : Cpu :=
  ((popState u 6).setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation s)

theorem returned_saved (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨181, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none)
    (saved : ∀ k < 6, u.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k))
    (k : Nat) (fit : k < 6) :
    (returned s u).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
  have value := pops_register s u startPC startSP live 6 k (by decide) fit
  have loaded : (popState u 6).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
    simpa [show 6-k ≤ 6 by omega, saved k fit] using value
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [returned, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView] using loaded

end Discv5.ShellReceive.MacOS.X86_64
