import Proofs.Discv5ShellClockX86_64MacosOutput

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def argPointer (s t : Cpu) : Cpu :=
  let u := stored s t
  ((u.setReg .q .rdi (output s + 8#64)).setRip (pcAt s.rip 14))
def argLength (s t : Cpu) : Cpu :=
  let u := argPointer s t
  ((u.setReg .d .rsi 32).setRip (pcAt s.rip 15))
theorem setup_facts (s t : Cpu) (live : t.ms = none) :
    (argPointer s t).ms = none ∧ (argLength s t).ms = none ∧
    (argPointer s t).mem = (stored s t).mem ∧ (argLength s t).mem = (stored s t).mem ∧
    CallPermitted (argLength s t) (output s) := by
  simp [argPointer, argLength, stored, branched, tested, CallPermitted, live, Cpu.setReg,
    Cpu.setRip, Regs.set, Value.writeView, Value.trunc, Size.mask]

theorem setup {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion)
    (live : t.ms = none) (saved : t.regs.rbx = output s) (stable : CodeStable s t) :
    Replay random rngAPI s.rip (continuation s) (output s) (stored s t)
      [observe (stored s t) (instruction 13), observe (argPointer s t) (instruction 14)] (argLength s t) := by
  have facts := setup_facts s t live
  have st : CodeStable s (stored s t) := stored_stable entry stable
  have stab (u : Cpu) (eq : u.mem = (stored s t).mem) : CodeStable s u := by
    intro a code
    rw [eq]
    exact st a code
  have x13 : step ⟨.lea .q .rdi {base := some .rbx, disp := 8}, 4⟩ (stored s t) = argPointer s t := by
    rw [step_lea (s := stored s t) (len := 4) .q .rdi _ live rfl]
    simp [argPointer, stored, branched, tested, saved, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
      Regs.get, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have x14 : step ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ (argPointer s t) = argLength s t := by
    simp [argLength, argPointer, stored, branched, tested, step, wellFormed2, Operand.isMem,
      Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have g13 := slot_guards entry 13 (s := stored s t) rfl (entry.returnOutside _ (by simp))
  have g14 := slot_guards entry 14 (s := argPointer s t) rfl (entry.returnOutside _ (by simp))
  have a := userStep (s := stored s t) entry random 13 live g13.1 g13.2 st rfl x13
  have b := userStep entry random 14 facts.1 g14.1 g14.2 (stab _ facts.2.2.1) rfl x14
  exact a.append b

end Discv5.ShellClock.X86_64.Macos
