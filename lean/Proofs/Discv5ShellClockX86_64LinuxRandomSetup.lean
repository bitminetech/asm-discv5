import Proofs.Discv5ShellClockX86_64LinuxOutput

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def argPointer (s t : Cpu) : Cpu :=
  let u := stored s t
  ((u.setReg .q .rdi (output s + 8#64)).setRip (pcAt s.rip 14))
def argLength (s t : Cpu) : Cpu :=
  let u := argPointer s t
  ((u.setReg .d .rsi 32).setRip (pcAt s.rip 15))
def argFlags (s t : Cpu) : Cpu :=
  let u := argLength s t
  let v := u.setReg .d .rdx 0
  {v with
    flags := Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags
    oracle := {u.oracle with cursor := u.oracle.cursor + 1}
    rip := pcAt s.rip 16}
def argNumber (s t : Cpu) : Cpu :=
  let u := argFlags s t
  ((u.setReg .d .rax 318).setRip (pcAt s.rip 17))

theorem setup_facts (s t : Cpu) (live : t.ms = none) :
    (argPointer s t).ms = none ∧ (argLength s t).ms = none ∧
    (argFlags s t).ms = none ∧ (argNumber s t).ms = none ∧
    (argPointer s t).mem = (stored s t).mem ∧ (argLength s t).mem = (stored s t).mem ∧
    (argFlags s t).mem = (stored s t).mem ∧ (argNumber s t).mem = (stored s t).mem ∧
    (argNumber s t).regs.rdi = output s + 8#64 ∧ (argNumber s t).regs.rsi = 32 ∧
    (argNumber s t).regs.rdx = 0 ∧ (argNumber s t).regs.rax = 318 := by
  simp [argPointer, argLength, argFlags, argNumber, stored, branched, tested, live, Cpu.setReg,
    Cpu.setRip, Regs.set, Value.writeView, Value.trunc, Size.mask]

theorem setup {g : Grants} {s t : Cpu} (entry : Entry g s) (random : RandomCompletion)
    (live : t.ms = none) (saved : t.regs.rbx = output s) (stable : CodeStable s t) :
    Replay random s.rip (continuation s) (output s) (stored s t)
      [observe (stored s t) 13, observe (argPointer s t) 14,
       observe (argLength s t) 15, observe (argFlags s t) 16] (argNumber s t) := by
  have facts := setup_facts s t live
  have st : CodeStable s (stored s t) := stored_stable entry stable
  have stab (u : Cpu) (eq : u.mem = (stored s t).mem) : CodeStable s u := by
    intro a code
    rw [eq]
    exact st a code
  have x13 : step ⟨.lea .q .rdi {base := some .rbx, disp := 8}, 4⟩ (stored s t) = argPointer s t := by
    rw [step_lea (s := stored s t) (len := 4) .q .rdi _ live rfl]
    simp [argPointer, stored, branched, tested, saved, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
      Regs.get, pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have x14 : step ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ (argPointer s t) = argLength s t := by
    simp [argLength, argPointer, stored, branched, tested, step, wellFormed2, Operand.isMem,
      Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have x15 : step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (argLength s t) = argFlags s t := by
    rw [step_xor_reg_reg .d .rdx .rdx facts.2.1]
    simp [argFlags, argLength, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Cpu.getReg, Regs.get, BitVec.xor_self, Value.trunc,
      pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have x16 : step ⟨.mov .d (.reg .rax) (.imm 318), 5⟩ (argFlags s t) = argNumber s t := by
    simp [argNumber, argFlags, argLength, argPointer, stored, branched, tested, step, wellFormed2, Operand.isMem,
      Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have a := userStep (s := stored s t) entry random 13 _ rfl live st rfl x13
  have b := userStep entry random 14 _ rfl facts.1 (stab _ facts.2.2.2.2.1) rfl x14
  have c := userStep entry random 15 _ rfl facts.2.1 (stab _ facts.2.2.2.2.2.1) rfl x15
  have d := userStep entry random 16 _ rfl facts.2.2.1 (stab _ facts.2.2.2.2.2.2.1) rfl x16
  exact a.append (b.append (c.append d))

theorem random_step {g : Grants} {s t : Cpu} (entry : Entry g s) (random : RandomCompletion)
    (live : t.ms = none) (stable : CodeStable s t) :
    Replay random s.rip (continuation s) (output s) (argNumber s t)
      [randomEvent (argNumber s t) random] (completeRandom random (argNumber s t)) := by
  have facts := setup_facts s t live
  have code : CodeStable s (argNumber s t) := by
    intro a inside
    rw [facts.2.2.2.2.2.2.2.1]
    exact stored_stable entry stable a inside
  have atPC : (argNumber s t).rip = pcAt s.rip trapSlot := rfl
  have fetched := liveFetch entry code trapSlot atPC
  change fetch (argNumber s t) 2 = bytesAt trapSlot at fetched
  refine .random facts.2.2.2.1 (insideText entry trapSlot atPC) atPC fetched ?_ ?_ ?_ ?_ ?_ (.done _)
  · rw [fetched, image_decode]
    rfl
  · exact facts.2.2.2.2.2.2.2.2.2.2.2
  · exact facts.2.2.2.2.2.2.2.2.1
  · exact facts.2.2.2.2.2.2.2.2.2.1
  · exact facts.2.2.2.2.2.2.2.2.2.2.1

end Discv5.ShellClock.X86_64.Linux
