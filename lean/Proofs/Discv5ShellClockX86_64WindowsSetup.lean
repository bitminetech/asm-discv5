import Proofs.Discv5ShellClockX86_64WindowsOutput

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def zeroHandle (s t : Cpu) : Cpu :=
  let u := stored s t
  let v := u.setReg .d .rcx 0
  {v with
    flags := Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags
    oracle := {u.oracle with cursor := u.oracle.cursor + 1}
    rip := pcAt s.rip 17}

def argPointer (s t : Cpu) : Cpu :=
  let u := zeroHandle s t
  ((u.setReg .q .rdx (output s + 8#64)).setRip (pcAt s.rip 18))

def argLength (s t : Cpu) : Cpu :=
  let u := argPointer s t
  ((u.setReg .d .r8 32).setRip (pcAt s.rip 19))

def argFlags (s t : Cpu) : Cpu :=
  let u := argLength s t
  ((u.setReg .d .r9 2).setRip (pcAt s.rip 20))

theorem setup_facts (s t : Cpu) (live : t.ms = none) :
    (zeroHandle s t).ms = none ∧ (argPointer s t).ms = none ∧
    (argLength s t).ms = none ∧ (argFlags s t).ms = none ∧
    (zeroHandle s t).mem = (stored s t).mem ∧ (argPointer s t).mem = (stored s t).mem ∧
    (argLength s t).mem = (stored s t).mem ∧ (argFlags s t).mem = (stored s t).mem ∧
    CallPermitted (argFlags s t) (output s) := by
  simp [zeroHandle, argPointer, argLength, argFlags, CallPermitted, stored, afterNops, live,
    Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc, Size.mask]

theorem setup {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion)
    (live : t.ms = none) (saved : t.regs.rbx = output s) (stable : CodeStable s t) :
    Replay random rngAPI s.rip (continuation s) (output s) (stored s t)
      [observe (stored s t) (instruction 16), observe (zeroHandle s t) (instruction 17),
       observe (argPointer s t) (instruction 18), observe (argLength s t) (instruction 19)] (argFlags s t) := by
  have facts := setup_facts s t live
  have st : CodeStable s (stored s t) := stored_stable entry stable
  have stab (u : Cpu) (eq : u.mem = (stored s t).mem) : CodeStable s u := by
    intro a code
    rw [eq]
    exact st a code
  have x16 : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (stored s t) = zeroHandle s t := by
    rw [step_xor_reg_reg (s := stored s t) .d .rcx .rcx live]
    simp [zeroHandle, stored, afterNops, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Cpu.getReg,
      Regs.get, BitVec.xor_self, Value.trunc, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have x17 : step ⟨.lea .q .rdx {base := some .rbx, disp := 8}, 4⟩ (zeroHandle s t) = argPointer s t := by
    rw [step_lea (s := zeroHandle s t) (len := 4) .q .rdx _ facts.1 rfl]
    simp [argPointer, zeroHandle, stored, afterNops, saved, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, saved, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have x18 : step ⟨.mov .d (.reg .r8) (.imm 32), 6⟩ (argPointer s t) = argLength s t := by
    simp [argLength, argPointer, zeroHandle, stored, afterNops, step, wellFormed2, Operand.isMem,
      Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have x19 : step ⟨.mov .d (.reg .r9) (.imm 2), 6⟩ (argLength s t) = argFlags s t := by
    simp [argFlags, argLength, argPointer, zeroHandle, stored, afterNops, step, wellFormed2, Operand.isMem,
      Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have pc16 : (stored s t).rip = pcAt s.rip 16 := rfl
  have pc17 : (zeroHandle s t).rip = pcAt s.rip 17 := rfl
  have pc18 : (argPointer s t).rip = pcAt s.rip 18 := rfl
  have pc19 : (argLength s t).rip = pcAt s.rip 19 := rfl
  have g16 := slot_guards entry 16 pc16 (entry.returnOutside _ (by simp))
  have g17 := slot_guards entry 17 pc17 (entry.returnOutside _ (by simp))
  have g18 := slot_guards entry 18 pc18 (entry.returnOutside _ (by simp))
  have g19 := slot_guards entry 19 pc19 (entry.returnOutside _ (by simp))
  have a := userStep (s := stored s t) (t := zeroHandle s t) entry random 16 live g16.1 g16.2 st pc16 (by exact x16)
  have b := userStep (t := argPointer s t) entry random 17 facts.1 g17.1 g17.2 (stab _ facts.2.2.2.2.1) pc17 (by exact x17)
  have c := userStep (t := argLength s t) entry random 18 facts.2.1 g18.1 g18.2 (stab _ facts.2.2.2.2.2.1) pc18 (by exact x18)
  have d := userStep (t := argFlags s t) entry random 19 facts.2.2.1 g19.1 g19.2 (stab _ facts.2.2.2.2.2.2.1) pc19 (by exact x19)
  exact a.append (b.append (c.append d))

end Discv5.ShellClock.X86_64.Windows
