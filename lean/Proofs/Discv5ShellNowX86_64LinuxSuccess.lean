import Proofs.Discv5ShellNowX86_64LinuxPrepare
import X86.Effects

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def multiplied (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  let u := branched (.sample sample saved) s
  let cursor := u.oracle.cursor
  {u with
    regs := u.regs.set .rcx (Value.imulPair .q sample.seconds 1000).1
    flags := Flags.mulFlags (Value.imulOverflow .q sample.seconds 1000)
      (u.oracle.bits cursor) (u.oracle.bits (cursor+1))
      (u.oracle.bits (cursor+2)) (u.oracle.bits (cursor+3)) u.flags
    oracle := {u.oracle with cursor := cursor+4}
    rip := pcAt s.rip 10}

def loaded (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ (multiplied sample saved s)
def cleared (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (loaded sample saved s)
def divisor (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  step ⟨.mov .d (.reg .r8) (.imm 1000000), 6⟩ (cleared sample saved s)
def divided (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  step ⟨.muldiv .div .q (.reg .r8), 3⟩ (divisor sample saved s)
def summed (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  step ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ (divided sample saved s)

theorem multiply_effect {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    step ⟨.imulr .q .rcx (.mem {base := some .rsp}) (some 1000), 8⟩
        (branched (.sample sample saved) s) = multiplied sample saved s := by
  have branch := sample_branch entry sample saved
  have read := (clock_sample entry sample saved).1
  rw [X86.step_imulr .q .rcx (.mem {base := some .rsp}) (some 1000) branch.2.2.2.1 (by decide) rfl]
  simp only [Cpu.readOperand, Cpu.readMem, Regs.get, Value.trunc,
    show Size.mask .q = BitVec.allOnes 64 from rfl, BitVec.and_allOnes,
    Value.writeView_q, multiplied, Ea.addr, Ea.offset, Bool.false_eq_true, if_false, BitVec.add_zero]
  rw [branch.2.2.1, branch.2.2.2.2]
  simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
  rw [read, branch.1]
  simp [pcAt, offset, offsets, BitVec.add_assoc]
  decide +kernel

theorem multiply_step {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    let c := ClockCompletion.sample sample saved
    Replay c s.rip s.regs.rsp (continuation s) (branched c s)
      [userEvent (branched c s) 9] (multiplied sample saved s) := by
  dsimp only
  have branch := sample_branch entry sample saved
  have stable : CodeStable s (branched (.sample sample saved) s) := by
    intro a code
    rw [branch.2.2.2.2]
    exact clock_stable entry _ a code
  exact userStep entry _ 9 _ rfl branch.2.2.2.1 stable branch.1 (multiply_effect entry sample saved)

private theorem load_registers (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ u
    v.regs.rax = u.mem.readSize .q (u.regs.rsp + 8) ∧ v.regs.rcx = u.regs.rcx ∧ v.ms = none := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Regs.set, Regs.get,
    Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset, BitVec.and_allOnes]

private theorem clear_registers (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ u
    v.regs.rax = u.regs.rax ∧ v.regs.rdx = 0 ∧ v.regs.rcx = u.regs.rcx ∧ v.ms = none := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

private theorem divisor_registers (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.mov .d (.reg .r8) (.imm 1000000), 6⟩ u
    v.regs.rax = u.regs.rax ∧ v.regs.rdx = u.regs.rdx ∧ v.regs.r8 = 1000000 ∧ v.regs.rcx = u.regs.rcx ∧ v.ms = none := by
  rw [step_mov_reg_imm .d .r8 1000000 live]
  simp [Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, live]

theorem divisor_state {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (divisor sample saved s).regs.rax = sample.nanoseconds ∧
    (divisor sample saved s).regs.rdx = 0 ∧ (divisor sample saved s).regs.r8 = 1000000 ∧
    (divisor sample saved s).regs.rcx = (Value.imulPair .q sample.seconds 1000).1 ∧
    (divisor sample saved s).ms = none := by
  have branch := sample_branch entry sample saved
  have sampleRead := (clock_sample entry sample saved).2
  have live : (multiplied sample saved s).ms = none := branch.2.2.2.1
  have stack : (multiplied sample saved s).regs.rsp = (timespec s.regs.rsp).base := branch.2.2.1
  have memory : (multiplied sample saved s).mem = (clocked (.sample sample saved) s).mem := branch.2.2.2.2
  have rcx : (multiplied sample saved s).regs.rcx = (Value.imulPair .q sample.seconds 1000).1 := by simp [multiplied, Regs.set]
  have a := load_registers (multiplied sample saved s) live
  change (loaded sample saved s).regs.rax = (multiplied sample saved s).mem.readSize .q ((multiplied sample saved s).regs.rsp + 8) ∧ (loaded sample saved s).regs.rcx = (multiplied sample saved s).regs.rcx ∧ (loaded sample saved s).ms = none at a
  have b := clear_registers (loaded sample saved s) a.2.2
  change (cleared sample saved s).regs.rax = (loaded sample saved s).regs.rax ∧ (cleared sample saved s).regs.rdx = 0 ∧ (cleared sample saved s).regs.rcx = (loaded sample saved s).regs.rcx ∧ (cleared sample saved s).ms = none at b
  have d := divisor_registers (cleared sample saved s) b.2.2.2
  change (divisor sample saved s).regs.rax = (cleared sample saved s).regs.rax ∧ (divisor sample saved s).regs.rdx = (cleared sample saved s).regs.rdx ∧ (divisor sample saved s).regs.r8 = 1000000 ∧ (divisor sample saved s).regs.rcx = (cleared sample saved s).regs.rcx ∧ (divisor sample saved s).ms = none at d
  rw [stack, memory, sampleRead] at a
  exact ⟨d.1.trans (b.1.trans a.1), d.2.1.trans b.2.1, d.2.2.1, d.2.2.2.1.trans (b.2.2.1.trans (a.2.1.trans rcx)), d.2.2.2.2⟩

private theorem load_info (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ u
    v.ms = none ∧ v.rip = u.rip + 5 ∧ v.mem = u.mem := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Regs.set, Regs.get, Value.writeView, Value.trunc]

private theorem clear_info (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ u
    v.ms = none ∧ v.rip = u.rip + 2 ∧ v.mem = u.mem := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

private theorem divisor_info (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.mov .d (.reg .r8) (.imm 1000000), 6⟩ u
    v.ms = none ∧ v.rip = u.rip + 6 ∧ v.mem = u.mem := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

theorem before_division {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (multiplied sample saved s).ms = none ∧ (loaded sample saved s).ms = none ∧
    (cleared sample saved s).ms = none ∧ (divisor sample saved s).ms = none ∧
    (multiplied sample saved s).rip = pcAt s.rip 10 ∧ (loaded sample saved s).rip = pcAt s.rip 11 ∧
    (cleared sample saved s).rip = pcAt s.rip 12 ∧ (divisor sample saved s).rip = pcAt s.rip 13 ∧
    (multiplied sample saved s).mem = (clocked (.sample sample saved) s).mem ∧
    (loaded sample saved s).mem = (clocked (.sample sample saved) s).mem ∧
    (cleared sample saved s).mem = (clocked (.sample sample saved) s).mem ∧
    (divisor sample saved s).mem = (clocked (.sample sample saved) s).mem := by
  have branch := sample_branch entry sample saved
  have aLive : (multiplied sample saved s).ms = none := branch.2.2.2.1
  have aPC : (multiplied sample saved s).rip = pcAt s.rip 10 := rfl
  have aMem : (multiplied sample saved s).mem = (clocked (.sample sample saved) s).mem := branch.2.2.2.2
  have b := load_info (multiplied sample saved s) aLive
  change (loaded sample saved s).ms = none ∧ (loaded sample saved s).rip = (multiplied sample saved s).rip + 5 ∧ (loaded sample saved s).mem = (multiplied sample saved s).mem at b
  have c := clear_info (loaded sample saved s) b.1
  change (cleared sample saved s).ms = none ∧ (cleared sample saved s).rip = (loaded sample saved s).rip + 2 ∧ (cleared sample saved s).mem = (loaded sample saved s).mem at c
  have d := divisor_info (cleared sample saved s) c.1
  change (divisor sample saved s).ms = none ∧ (divisor sample saved s).rip = (cleared sample saved s).rip + 6 ∧ (divisor sample saved s).mem = (cleared sample saved s).mem at d
  refine ⟨aLive, b.1, c.1, d.1, aPC, ?_, ?_, ?_, aMem, b.2.2.trans aMem,
    c.2.2.trans (b.2.2.trans aMem), d.2.2.trans (c.2.2.trans (b.2.2.trans aMem))⟩
  · rw [b.2.1, aPC]; simp [pcAt, offset, offsets, BitVec.add_assoc]; decide +kernel
  · rw [c.2.1, b.2.1, aPC]; simp [pcAt, offset, offsets, BitVec.add_assoc]; decide +kernel
  · rw [d.2.1, c.2.1, b.2.1, aPC]; simp [pcAt, offset, offsets, BitVec.add_assoc]; decide +kernel

theorem load_divisor {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    let c := ClockCompletion.sample sample saved
    Replay c s.rip s.regs.rsp (continuation s) (multiplied sample saved s)
      [userEvent (multiplied sample saved s) 10, userEvent (loaded sample saved s) 11,
       userEvent (cleared sample saved s) 12] (divisor sample saved s) := by
  dsimp only
  obtain ⟨multLive, loadLive, clearLive, _, multPC, loadPC, clearPC, _, multMem, loadMem, clearMem, _⟩ :=
    before_division entry sample saved
  have stable : CodeStable s (clocked (.sample sample saved) s) := clock_stable entry _
  have aStable : CodeStable s (multiplied sample saved s) := by
    intro a code; rw [multMem]; exact stable a code
  have bStable : CodeStable s (loaded sample saved s) := by
    intro a code; rw [loadMem]; exact stable a code
  have cStable : CodeStable s (cleared sample saved s) := by
    intro a code; rw [clearMem]; exact stable a code
  have a := userStep entry (.sample sample saved) 10 _ rfl multLive aStable multPC
    (show step _ (multiplied sample saved s) = loaded sample saved s from rfl)
  have b := userStep entry (.sample sample saved) 11 _ rfl loadLive bStable loadPC
    (show step _ (loaded sample saved s) = cleared sample saved s from rfl)
  have c := userStep entry (.sample sample saved) 12 _ rfl clearLive cStable clearPC
    (show step _ (cleared sample saved s) = divisor sample saved s from rfl)
  exact a.append (b.append c)

theorem divided_values {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (divided sample saved s).regs.rax = BitVec.ofNat 64 (sample.nanoseconds.toNat / 1000000) ∧
    (divided sample saved s).regs.rcx = (Value.imulPair .q sample.seconds 1000).1 ∧
    (divided sample saved s).ms = none := by
  have values := divisor_state entry sample saved
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [divided, step, Cpu.stopped, values, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full, dividend sample]
  have quotient := dividend sample
  change Value.divPairU .q 0#64 sample.nanoseconds 1000000#64 = _ at quotient
  rw [quotient]
  simp [values]

theorem summed_value {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (summed sample saved s).regs.rax = Discv5.ShellNow.reference (.time sample) := by
  have values := divided_values entry sample saved
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [summed, step, Cpu.stopped, values, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView, Value.trunc,
    Size.mask, Flags.addResult, wellFormed2, Operand.isMem, full]
  exact resultArithmetic sample

end Discv5.ShellNow.X86_64.Linux
