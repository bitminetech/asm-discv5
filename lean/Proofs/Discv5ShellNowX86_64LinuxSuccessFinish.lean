import Proofs.Discv5ShellNowX86_64LinuxSuccess

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def successRestored (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  step ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ (summed sample saved s)
def successReturned (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : Cpu :=
  step ⟨.ret, 1⟩ (successRestored sample saved s)

theorem after_division {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (divided sample saved s).rip = pcAt s.rip 14 ∧
    (divided sample saved s).mem = (clocked (.sample sample saved) s).mem := by
  have values := divisor_state entry sample saved
  have states := before_division entry sample saved
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [divided, step, Cpu.stopped, values, states, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full, pcAt, offset, offsets, BitVec.add_assoc]
  have quotient := dividend sample
  change Value.divPairU .q 0#64 sample.nanoseconds 1000000#64 = _ at quotient
  rw [quotient]
  simp [states, pcAt, offset, offsets, BitVec.add_assoc]
  decide +kernel

theorem after_addition {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (summed sample saved s).rip = pcAt s.rip 15 ∧ (summed sample saved s).ms = none ∧
    (summed sample saved s).mem = (clocked (.sample sample saved) s).mem := by
  have values := divided_values entry sample saved
  have state := after_division entry sample saved
  simp [summed, step, Cpu.stopped, values, state, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView, Value.trunc,
    Size.mask, Flags.addResult, wellFormed2, Operand.isMem, pcAt, offset, offsets, BitVec.add_assoc]
  decide +kernel

theorem divide_and_add {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    let c := ClockCompletion.sample sample saved
    Replay c s.rip s.regs.rsp (continuation s) (divisor sample saved s)
      [userEvent (divisor sample saved s) 13, userEvent (divided sample saved s) 14]
      (summed sample saved s) := by
  dsimp only
  have before := before_division entry sample saved
  have values := divided_values entry sample saved
  have after := after_division entry sample saved
  have stable : CodeStable s (clocked (.sample sample saved) s) := clock_stable entry _
  have aStable : CodeStable s (divisor sample saved s) := by
    intro a code; rw [before.2.2.2.2.2.2.2.2.2.2.2]; exact stable a code
  have bStable : CodeStable s (divided sample saved s) := by
    intro a code; rw [after.2]; exact stable a code
  have a := userStep entry (.sample sample saved) 13 _ rfl before.2.2.2.1 aStable
    before.2.2.2.2.2.2.2.1 (show step _ (divisor sample saved s) = divided sample saved s from rfl)
  have b := userStep entry (.sample sample saved) 14 _ rfl values.2.2 bStable after.1
    (show step _ (divided sample saved s) = summed sample saved s from rfl)
  exact a.append b

private theorem load_sp (u : Cpu) (live : u.ms = none) :
    (step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ u).regs.rsp = u.regs.rsp := by
  rw [step_mov_reg_mem .q .rax _ live rfl]
  rfl

private theorem clear_sp (u : Cpu) (live : u.ms = none) :
    (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ u).regs.rsp = u.regs.rsp := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

private theorem divisor_sp (u : Cpu) (live : u.ms = none) :
    (step ⟨.mov .d (.reg .r8) (.imm 1000000), 6⟩ u).regs.rsp = u.regs.rsp := by
  rw [step_mov_reg_imm .d .r8 1000000 live]
  rfl

private theorem division_sp (u : Cpu) (live : u.ms = none) :
    (step ⟨.muldiv .div .q (.reg .r8), 3⟩ u).regs.rsp = u.regs.rsp := by
  simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
    Cpu.readOperand, Cpu.getReg, Cpu.mdHi, Cpu.undefBit, Oracle.draw, Cpu.setFlags,
    Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Cpu.halt, Regs.set, Regs.get, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked, Bool.false_and, Bool.not_false]
  split <;> try rfl <;> split <;> rfl

private theorem sum_sp (u : Cpu) (live : u.ms = none) :
    (step ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ u).regs.rsp = u.regs.rsp := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

theorem success_stack {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (summed sample saved s).regs.rsp = (timespec s.regs.rsp).base := by
  have branch := sample_branch entry sample saved
  have states := before_division entry sample saved
  have dividedLive := (divided_values entry sample saved).2.2
  calc
    (summed sample saved s).regs.rsp = (divided sample saved s).regs.rsp := sum_sp _ dividedLive
    _ = (divisor sample saved s).regs.rsp := division_sp _ states.2.2.2.1
    _ = (cleared sample saved s).regs.rsp := divisor_sp _ states.2.2.1
    _ = (loaded sample saved s).regs.rsp := clear_sp _ states.2.1
    _ = (multiplied sample saved s).regs.rsp := load_sp _ states.1
    _ = (timespec s.regs.rsp).base := branch.2.2.1

theorem success_restored {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (successRestored sample saved s).rip = pcAt s.rip 16 ∧
    (successRestored sample saved s).regs.rax = Discv5.ShellNow.reference (.time sample) ∧
    (successRestored sample saved s).regs.rsp = s.regs.rsp ∧ (successRestored sample saved s).ms = none ∧
    (successRestored sample saved s).mem = (clocked (.sample sample saved) s).mem := by
  have state := after_addition entry sample saved
  have stack := success_stack entry sample saved
  have value := summed_value entry sample saved
  rw [successRestored, Discv5.Bucket.X86_64.immediate_add _ .rsp 24 4 state.2.1]
  simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get, state, stack, value,
    timespec, frame, pcAt, offset, offsets, BitVec.add_assoc]
  simp only [BitVec.sub_add_cancel, and_true]
  decide +kernel

theorem success_address {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    continuation (successRestored sample saved s) = continuation s := by
  have state := success_restored entry sample saved
  have arguments := ready_arguments s entry.live
  have memory := (preparation_state s entry.live).2.2.2.2.2.2.2.2.2
  unfold continuation
  rw [state.2.2.1, state.2.2.2.2]
  change ((ClockCompletion.sample sample saved).writeMemory (ready s).regs.rsi (ready s).mem).readSize .q s.regs.rsp = _
  rw [arguments.2.2, memory]
  exact returnBytes entry s.mem (.sample sample saved)

theorem success_returned {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (successReturned sample saved s).rip = continuation s ∧
    (successReturned sample saved s).regs.rax = Discv5.ShellNow.reference (.time sample) ∧
    (successReturned sample saved s).regs.rsp = s.regs.rsp + 8 ∧
    (successReturned sample saved s).ms = none ∧
    (successReturned sample saved s).mem = (clocked (.sample sample saved) s).mem := by
  have state := success_restored entry sample saved
  have address := success_address entry sample saved
  have word : (clocked (.sample sample saved) s).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    simpa [continuation, state.2.2.1, state.2.2.2.2] using address
  have native : X86.canonical (Discv5.Bucket.X86_64.continuation (successRestored sample saved s)) = true := by
    change X86.canonical (continuation (successRestored sample saved s)) = true
    rw [address]
    exact entry.resume.1
  rw [successReturned, Discv5.Bucket.X86_64.return_effect _ state.2.2.2.1 native]
  simp [Cpu.setRip, Cpu.setReg, Regs.set, address, state, word, Discv5.Bucket.X86_64.continuation, continuation]

theorem success_epilogue {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    let c := ClockCompletion.sample sample saved
    Replay c s.rip s.regs.rsp (continuation s) (summed sample saved s)
      [userEvent (summed sample saved s) 15, userEvent (successRestored sample saved s) 16]
      (successReturned sample saved s) := by
  dsimp only
  have state := after_addition entry sample saved
  have finish := success_restored entry sample saved
  have stable : CodeStable s (clocked (.sample sample saved) s) := clock_stable entry _
  have aStable : CodeStable s (summed sample saved s) := by
    intro a code; rw [state.2.2]; exact stable a code
  have bStable : CodeStable s (successRestored sample saved s) := by
    intro a code; rw [finish.2.2.2.2]; exact stable a code
  have a := userStep entry (.sample sample saved) 15 _ rfl state.2.1 aStable state.1
    (show step _ (summed sample saved s) = successRestored sample saved s from rfl)
  have b := userStep entry (.sample sample saved) 16 _ rfl finish.2.2.2.1 bStable finish.1
    (show step _ (successRestored sample saved s) = successReturned sample saved s from rfl)
  exact a.append b

def successTrace (sample : Discv5.ShellNow.Timespec) (saved : Val) (s : Cpu) : List Observation :=
  let c := ClockCompletion.sample sample saved
  [userEvent s 0, userEvent (pushed s) 1, userEvent (clockId s) 2,
   userEvent (clockAddress s) 3, clockEvent (ready s) c,
   userEvent (clocked c s) 5, userEvent (copiedStatus c s) 6, userEvent (zeroed c s) 7,
   userEvent (tested c s) 8, userEvent (branched c s) 9,
   userEvent (multiplied sample saved s) 10, userEvent (loaded sample saved s) 11,
   userEvent (cleared sample saved s) 12, userEvent (divisor sample saved s) 13,
   userEvent (divided sample saved s) 14, userEvent (summed sample saved s) 15,
   userEvent (successRestored sample saved s) 16]

theorem run_success {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    Finished (.sample sample saved) s (successReturned sample saved s) (successTrace sample saved s) := by
  refine ⟨?_, (success_returned entry sample saved).1⟩
  exact (prepare entry _).append ((check_status entry _).append ((branch_step entry _).append
    ((multiply_step entry sample saved).append ((load_divisor entry sample saved).append
      ((divide_and_add entry sample saved).append (success_epilogue entry sample saved))))))

end Discv5.ShellNow.X86_64.Linux
