import Proofs.Discv5ShellClockX86_64LinuxTrace

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem completed_clock {g : Grants} {s t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {trace : Transcript} (run : Completed s clock r t trace) :
    ∃ child, Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) child trace.clock := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
    exact ⟨_, called⟩

theorem before_patch {g : Grants} {s : Cpu} (entry : Entry g s) (a : Val) (b : BitVec 8) :
    beforeExpected (patch s a b) = beforeExpected s := by
  have livePatch : (allocated (patch s a b)).ms = none := entry.live
  have f := prepared_facts entry
  have o6 (q : Cpu) : observe (afterPush q 6) 6 = ⟨(afterPush q 6).rip, 4, none, none, none⟩ := rfl
  have o7 (q : Cpu) : observe (allocated q) 7 = ⟨(allocated q).rip, 3, none, none, none⟩ := rfl
  have o8 (q : Cpu) : observe (savedOutput q) 8 = ⟨(savedOutput q).rip, 5, none, none, none⟩ := rfl
  simp only [beforeExpected, o6, o7, o8]
  have p6 : (afterPush (patch s a b) 6).rip = (afterPush s 6).rip := rfl
  have p7 : (allocated (patch s a b)).rip = (allocated s).rip := by
    change (patch s a b).rip + 14#64 = s.rip + 14#64
    rfl
  have savedRip (q : Cpu) (live : (allocated q).ms = none) :
      (savedOutput q).rip = (allocated q).rip + 3#64 := by
    simp [savedOutput, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
      Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask]
  have p8 : (savedOutput (patch s a b)).rip = (savedOutput s).rip := by
    rw [savedRip _ livePatch, savedRip _ f.1, p7]
  rw [p6, p7, p8]
  rfl

theorem peer_trace {g : Grants} {s t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {trace : Transcript} (run : Completed s clock r t trace) {a : Val} (peer : Peer s a) (b : BitVec 8) :
    ∃ after, Completed (patch s a b) clock r after trace := by
  have valid := patch_entry entry peer b
  obtain ⟨after, other, done⟩ := completed_exists valid clock r
  have caller1 := completed_traces entry clock r run
  have caller2 := completed_traces valid clock r done
  obtain ⟨child, childDone⟩ := completed_clock entry clock r run
  obtain ⟨patchedChild, patchedDone⟩ := completed_clock valid clock r done
  have pubEq : Discv5.ShellNow.X86_64.Linux.PublicEq (childEntry s) (childEntry (patch s a b)) clock clock := by
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [child_pc, child_pc]
      rfl
    · rw [child_stack entry, child_stack valid]
      rfl
    · rw [child_continuation entry, child_continuation valid]
      rfl
  have childTrace := X86_64.Linux.discv5_shell_now.equal.publicTrace g g clock clock
    (childEntry s) (childEntry (patch s a b)) child patchedChild trace.clock other.clock
    (child_entry entry) (child_entry valid) pubEq childDone patchedDone
  have beforeEq : trace.before = other.before := by
    rw [caller1.1, caller2.1, before_patch entry a b]
  have afterEq : trace.after = other.after := by
    rw [caller1.2, caller2.2]
    rfl
  have all : trace = other := by
    cases trace with
    | mk a1 b1 c1 =>
      cases other with
      | mk a2 b2 c2 =>
        change a1 = a2 at beforeEq
        change b1 = b2 at childTrace
        change c1 = c2 at afterEq
        cases beforeEq
        cases childTrace
        cases afterEq
        rfl
  rw [all]
  exact ⟨after, done⟩

theorem peer_concurrency {g : Grants} {s t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {trace : Transcript} (run : Completed s clock r t trace) {a : Val} (peer : Peer s a) (b : BitVec 8) :
    ∃ after, Completed (patch s a b) clock r after trace ∧ after.regs.rax = t.regs.rax ∧
      (∀ address, ¬(frame s.regs.rsp).Contains address → ¬(tick s).Contains address →
        after.mem.read address = (patch t a b).mem.read address) := by
  obtain ⟨after, done⟩ := peer_trace entry clock r run peer b
  obtain ⟨other, events, otherDone, status, frame⟩ := peer_frame entry clock r run peer b
  have eq := (done.unique (patch_entry entry peer b) otherDone).1
  subst other
  exact ⟨after, done, status, frame⟩

end Discv5.ShellClock.X86_64.Linux
