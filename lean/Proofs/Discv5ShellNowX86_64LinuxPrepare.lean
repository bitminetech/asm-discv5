import Proofs.Discv5ShellNowX86_64LinuxReplay
import Proofs.Discv5BucketX86_64Execute
import Proofs.Discv5ShellNowX86_64LinuxReadback
import Proofs.Discv5ShellNowX86_64LinuxArithmetic

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def pushed (s : Cpu) : Cpu :=
  (((s.setFlags (Flags.sub .q s.regs.rsp 24 s.flags)).setReg .q .rsp
    (s.regs.rsp - 24)).setRip (s.rip + 4))

def clockId (s : Cpu) : Cpu :=
  step ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ (pushed s)
def clockAddress (s : Cpu) : Cpu :=
  step ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ (clockId s)
def ready (s : Cpu) : Cpu :=
  step ⟨.mov .d (.reg .rax) (.imm 228), 5⟩ (clockAddress s)

def clocked (c : ClockCompletion) (s : Cpu) : Cpu := completeClock c (ready s)
def copiedStatus (c : ClockCompletion) (s : Cpu) : Cpu :=
  step ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩ (clocked c s)
def zeroed (c : ClockCompletion) (s : Cpu) : Cpu :=
  step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (copiedStatus c s)
def tested (c : ClockCompletion) (s : Cpu) : Cpu :=
  step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ (zeroed c s)
def branched (c : ClockCompletion) (s : Cpu) : Cpu :=
  step ⟨.jcc .ne 27, 2⟩ (tested c s)
def restored (c : ClockCompletion) (s : Cpu) : Cpu :=
  step ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ (branched c s)
def returned (c : ClockCompletion) (s : Cpu) : Cpu :=
  step ⟨.ret, 1⟩ (restored c s)

theorem ready_arguments (s : Cpu) (live : s.ms = none) :
    (ready s).regs.rax = 228 ∧ (ready s).regs.rdi = 1 ∧
    (ready s).regs.rsi = (timespec s.regs.rsp).base := by
  simp [ready, clockAddress, clockId, pushed, step, wellFormed2, Operand.isMem,
    Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, timespec, frame]
  exact BitVec.and_allOnes

theorem preparation_state (s : Cpu) (live : s.ms = none) :
    (pushed s).ms = none ∧ (clockId s).ms = none ∧ (clockAddress s).ms = none ∧
    (ready s).ms = none ∧ (clockId s).rip = pcAt s.rip 2 ∧
    (clockAddress s).rip = pcAt s.rip 3 ∧ (ready s).rip = pcAt s.rip 4 ∧
    (clockId s).mem = s.mem ∧ (clockAddress s).mem = s.mem ∧ (ready s).mem = s.mem := by
  simp [ready, clockAddress, clockId, pushed, step, wellFormed2, Operand.isMem,
    Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask,
    pcAt, offset, offsets, BitVec.add_assoc]
  decide +kernel

theorem push_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ s = pushed s := by
  exact Discv5.Bucket.X86_64.immediate_sub s .rsp 24 4 live

theorem push_step {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Replay c s.rip s.regs.rsp (continuation s) s [userEvent s 0] (pushed s) := by
  apply userStep entry c 0 _ rfl entry.live (fun _ _ => rfl) (by simp [pcAt, offset, offsets])
  exact push_effect s entry.live

theorem prepare {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Replay c s.rip s.regs.rsp (continuation s) s
      [userEvent s 0, userEvent (pushed s) 1, userEvent (clockId s) 2,
       userEvent (clockAddress s) 3, clockEvent (ready s) c] (completeClock c (ready s)) := by
  obtain ⟨pLive, idLive, addrLive, readyLive, idPC, addrPC, readyPC, idMem, addrMem, readyMem⟩ :=
    preparation_state s entry.live
  have pPC : (pushed s).rip = pcAt s.rip 1 := by simp [pushed, Cpu.setRip, pcAt, offset, offsets]
  have pStable : CodeStable s (pushed s) := fun _ _ => rfl
  have idStable : CodeStable s (clockId s) := fun a _ => congrArg (fun m => m.read a) idMem
  have addrStable : CodeStable s (clockAddress s) := fun a _ => congrArg (fun m => m.read a) addrMem
  have readyStable : CodeStable s (ready s) := fun a _ => congrArg (fun m => m.read a) readyMem
  have one := userStep entry c 1 _ rfl pLive pStable pPC (show step _ (pushed s) = clockId s from rfl)
  have two := userStep entry c 2 _ rfl idLive idStable idPC (show step _ (clockId s) = clockAddress s from rfl)
  have three := userStep entry c 3 _ rfl addrLive addrStable addrPC (show step _ (clockAddress s) = ready s from rfl)
  obtain ⟨number, clock, pointer⟩ := ready_arguments s entry.live
  have trap := trapStep entry c readyLive readyStable readyPC number clock pointer
  exact (push_step entry c).append (one.append (two.append (three.append trap)))

theorem clock_stable {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    CodeStable s (completeClock c (ready s)) := by
  intro a code
  have args := ready_arguments s entry.live
  have memory := (preparation_state s entry.live).2.2.2.2.2.2.2.2.2
  change (c.writeMemory (ready s).regs.rsi (ready s).mem).read a = s.mem.read a
  rw [args.2.2, memory]
  apply writeClockFrame entry
  intro inLoan
  exact entry.frameSeparate a code (loan_in_frame inLoan)

theorem status_state (s : Cpu) (live : s.ms = none) (c : ClockCompletion) :
    (clocked c s).ms = none ∧ (copiedStatus c s).ms = none ∧ (zeroed c s).ms = none ∧ (tested c s).ms = none ∧
    (clocked c s).rip = pcAt s.rip 5 ∧ (copiedStatus c s).rip = pcAt s.rip 6 ∧
    (zeroed c s).rip = pcAt s.rip 7 ∧ (tested c s).rip = pcAt s.rip 8 ∧
    (copiedStatus c s).mem = (clocked c s).mem ∧ (zeroed c s).mem = (clocked c s).mem ∧
    (tested c s).mem = (clocked c s).mem := by
  simp [tested, zeroed, copiedStatus, clocked, completeClock, ready, clockAddress, clockId,
    pushed, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get,
    Value.writeView, Value.trunc, Size.mask, pcAt, offset, offsets, BitVec.add_assoc]
  decide +kernel

theorem check_status {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Replay c s.rip s.regs.rsp (continuation s) (clocked c s)
      [userEvent (clocked c s) 5, userEvent (copiedStatus c s) 6,
       userEvent (zeroed c s) 7] (tested c s) := by
  obtain ⟨clockLive, copiedLive, zeroLive, _, clockPC, copiedPC, zeroPC, _, copiedMem, zeroMem, _⟩ :=
    status_state s entry.live c
  have stable : CodeStable s (clocked c s) := clock_stable entry c
  have copiedStable : CodeStable s (copiedStatus c s) := by
    intro a code
    rw [copiedMem]
    exact stable a code
  have zeroStable : CodeStable s (zeroed c s) := by
    intro a code
    rw [zeroMem]
    exact stable a code
  have a := userStep entry c 5 _ rfl clockLive stable clockPC
    (show step _ (clocked c s) = copiedStatus c s from rfl)
  have b := userStep entry c 6 _ rfl copiedLive copiedStable copiedPC
    (show step _ (copiedStatus c s) = zeroed c s from rfl)
  have d := userStep entry c 7 _ rfl zeroLive zeroStable zeroPC
    (show step _ (zeroed c s) = tested c s from rfl)
  exact a.append (b.append d)

theorem tested_values (s : Cpu) (live : s.ms = none) (c : ClockCompletion) :
    (tested c s).regs.rax = 0 ∧ (tested c s).flags.zf = (c.reply.status == 0) ∧
    (tested c s).regs.rsp = s.regs.rsp - 24 := by
  simp [tested, zeroed, copiedStatus, clocked, completeClock, ready, clockAddress, clockId,
    pushed, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get,
    Value.writeView, Value.trunc, Size.mask, Flags.logic, Flags.fromResult]
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp only [full]
  simp [Value.isZero, Value.trunc, Size.mask, full]

theorem branch_step {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Replay c s.rip s.regs.rsp (continuation s) (tested c s)
      [userEvent (tested c s) 8] (branched c s) := by
  obtain ⟨_, _, _, live, _, _, _, pc, _, _, memory⟩ := status_state s entry.live c
  have stable : CodeStable s (tested c s) := by
    intro a code
    rw [memory]
    exact clock_stable entry c a code
  exact userStep entry c 8 _ rfl live stable pc rfl

theorem branch_effect {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    branched c s = {(tested c s) with rip :=
      if c.reply.status == 0 then pcAt s.rip 9 else pcAt s.rip 15} := by
  obtain ⟨_, _, _, live, _, _, _, pc, _, _, _⟩ := status_state s entry.live c
  have inside := slotByte entry 15 0 (by decide)
  have canonicalTarget := (entry.codeGrant _ inside).2
  have target : canonical ((tested c s).rip + 2 + 27) = true := by
    rw [pc]
    simpa [pcAt, offset, offsets, BitVec.add_assoc] using canonicalTarget
  have effect := X86.step_jcc (s := tested c s) (len := 2) .ne 27 live (fun _ => target)
  rw [branched, effect, pc]
  simp [Cc.eval, (tested_values s entry.live c).2.1, pcAt, offset, offsets, BitVec.add_assoc]
  split <;> rfl

theorem error_branch {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (error : c.reply.status ≠ 0) :
    (branched c s).rip = pcAt s.rip 15 ∧ (branched c s).regs.rax = 0 ∧
    (branched c s).ms = none ∧ (branched c s).mem = (clocked c s).mem := by
  rw [branch_effect entry c]
  simp only [beq_iff_eq, error, ↓reduceIte]
  exact ⟨trivial, (tested_values s entry.live c).1, (status_state s entry.live c).2.2.2.1,
    (status_state s entry.live c).2.2.2.2.2.2.2.2.2.2⟩

theorem sample_branch {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    let c := ClockCompletion.sample sample saved
    (branched c s).rip = pcAt s.rip 9 ∧ (branched c s).regs.rax = 0 ∧
    (branched c s).regs.rsp = (timespec s.regs.rsp).base ∧
    (branched c s).ms = none ∧ (branched c s).mem = (clocked c s).mem := by
  dsimp only
  rw [branch_effect entry (.sample sample saved)]
  simp only [ClockCompletion.reply, Discv5.ShellNow.Reply.status, beq_self_eq_true, ↓reduceIte]
  exact ⟨trivial, (tested_values s entry.live _).1, (tested_values s entry.live _).2.2,
    (status_state s entry.live _).2.2.2.1, (status_state s entry.live _).2.2.2.2.2.2.2.2.2.2⟩

theorem restored_error {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (error : c.reply.status ≠ 0) :
    (restored c s).rip = pcAt s.rip 16 ∧ (restored c s).regs.rax = 0 ∧
    (restored c s).regs.rsp = s.regs.rsp ∧ (restored c s).ms = none ∧
    (restored c s).mem = (clocked c s).mem := by
  have branch := error_branch entry c error
  have stack : (branched c s).regs.rsp = s.regs.rsp - 24 := by
    rw [branch_effect entry c]
    exact (tested_values s entry.live c).2.2
  rw [restored, Discv5.Bucket.X86_64.immediate_add _ .rsp 24 4 branch.2.2.1]
  simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get, branch, stack,
    pcAt, offset, offsets, BitVec.add_assoc]
  simp only [BitVec.sub_add_cancel, and_true]
  decide +kernel

theorem error_return_address {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (error : c.reply.status ≠ 0) : continuation (restored c s) = continuation s := by
  have state := restored_error entry c error
  have arguments := ready_arguments s entry.live
  have memory := (preparation_state s entry.live).2.2.2.2.2.2.2.2.2
  unfold continuation
  rw [state.2.2.1, state.2.2.2.2]
  change (c.writeMemory (ready s).regs.rsi (ready s).mem).readSize .q s.regs.rsp = _
  rw [arguments.2.2, memory]
  exact returnBytes entry s.mem c

theorem error_epilogue {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (error : c.reply.status ≠ 0) :
    Replay c s.rip s.regs.rsp (continuation s) (branched c s)
      [userEvent (branched c s) 15, userEvent (restored c s) 16] (returned c s) := by
  have branch := error_branch entry c error
  have finish := restored_error entry c error
  have stable : CodeStable s (branched c s) := by
    intro a code
    rw [branch.2.2.2]
    exact clock_stable entry c a code
  have stable' : CodeStable s (restored c s) := by
    intro a code
    rw [finish.2.2.2.2]
    exact clock_stable entry c a code
  have first := userStep entry c 15 _ rfl branch.2.2.1 stable branch.1
    (show step _ (branched c s) = restored c s from rfl)
  have last := userStep entry c 16 _ rfl finish.2.2.2.1 stable' finish.1
    (show step _ (restored c s) = returned c s from rfl)
  exact first.append last

theorem error_returned {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (error : c.reply.status ≠ 0) :
    (returned c s).rip = continuation s ∧ (returned c s).regs.rax = 0 ∧
    (returned c s).regs.rsp = s.regs.rsp + 8 ∧ (returned c s).ms = none ∧
    (returned c s).mem = (clocked c s).mem := by
  have state := restored_error entry c error
  have address := error_return_address entry c error
  have word : (clocked c s).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    simpa [continuation, state.2.2.1, state.2.2.2.2] using address
  have native : X86.canonical (Discv5.Bucket.X86_64.continuation (restored c s)) = true := by
    change X86.canonical (continuation (restored c s)) = true
    rw [address]
    exact entry.resume.1
  rw [returned, Discv5.Bucket.X86_64.return_effect _ state.2.2.2.1 native]
  simp [Cpu.setRip, Cpu.setReg, Regs.set, address, state, word, Discv5.Bucket.X86_64.continuation, continuation]

def errorTrace (c : ClockCompletion) (s : Cpu) : List Observation :=
  [userEvent s 0, userEvent (pushed s) 1, userEvent (clockId s) 2,
   userEvent (clockAddress s) 3, clockEvent (ready s) c,
   userEvent (clocked c s) 5, userEvent (copiedStatus c s) 6,
   userEvent (zeroed c s) 7, userEvent (tested c s) 8,
   userEvent (branched c s) 15, userEvent (restored c s) 16]

theorem run_error {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (error : c.reply.status ≠ 0) : Finished c s (returned c s) (errorTrace c s) := by
  refine ⟨?_, (error_returned entry c error).1⟩
  exact (prepare entry c).append ((check_status entry c).append
    ((branch_step entry c).append (error_epilogue entry c error)))

theorem clock_sample {g : Grants} {s : Cpu} (entry : Entry g s)
    (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    (clocked (.sample sample saved) s).mem.readSize .q (timespec s.regs.rsp).base = sample.seconds ∧
    (clocked (.sample sample saved) s).mem.readSize .q ((timespec s.regs.rsp).base + 8) = sample.nanoseconds := by
  have arguments := ready_arguments s entry.live
  have memory := (preparation_state s entry.live).2.2.2.2.2.2.2.2.2
  change ((ClockCompletion.sample sample saved).writeMemory (ready s).regs.rsi (ready s).mem).readSize .q
      (timespec s.regs.rsp).base = sample.seconds ∧
    ((ClockCompletion.sample sample saved).writeMemory (ready s).regs.rsi (ready s).mem).readSize .q
      ((timespec s.regs.rsp).base + 8) = sample.nanoseconds
  rw [arguments.2.2, memory]
  exact readClockAt s.mem (timespec s.regs.rsp).base sample saved

end Discv5.ShellNow.X86_64.Linux
