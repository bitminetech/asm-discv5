import Proofs.Discv5ShellClockX86_64LinuxUnique

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants ClockCompletion)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem completed_exists {g : Grants} {s : Cpu} (entry : Entry g s) (clock : ClockCompletion) (r : RandomCompletion) :
    ∃ t trace, Completed s clock r t trace := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨t, trace, done, _, _⟩ := zero_result entry clock r zero
    exact ⟨t, trace, done⟩
  · obtain ⟨t, trace, done, _, _⟩ := positive_result entry clock r zero
    exact ⟨t, trace, done⟩

theorem before_extend {g : Grants} {s reached : Cpu} (entry : Entry g s) (r : RandomCompletion)
    {events : List Observation} (segment : Replay r s.rip (continuation s) (output s) s events reached) :
    ∃ rest, Replay r s.rip (continuation s) (output s) reached rest (childEntry s) := by
  have canonical := prepare entry r
  rcases segment.compare canonical with ⟨rest, _, tail⟩ | ⟨rest, _, tail⟩
  · exact ⟨rest, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry (child_pc s)
    exact ⟨[], .done _⟩

theorem child_extend {g : Grants} {s reached : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    {events : List Discv5.ShellNow.X86_64.Linux.Observation}
    (segment : Discv5.ShellNow.X86_64.Linux.Replay clock (childEntry s).rip (childEntry s).regs.rsp
      (Discv5.ShellNow.X86_64.Linux.continuation (childEntry s)) (childEntry s) events reached) :
    ∃ terminal rest, Discv5.ShellNow.X86_64.Linux.Replay clock (childEntry s).rip (childEntry s).regs.rsp
      (Discv5.ShellNow.X86_64.Linux.continuation (childEntry s)) reached rest terminal ∧
      terminal.rip = Discv5.ShellNow.X86_64.Linux.continuation (childEntry s) := by
  obtain ⟨terminal, full, finished, _, _, _, _, _⟩ := checked_child entry clock
  obtain ⟨rest, _, tail⟩ := finished.1.prefix finished.2 segment
  exact ⟨terminal, rest, tail, finished.2⟩

theorem after_extend {g : Grants} {s child reached : Cpu} (entry : Entry g s)
    (clock : ClockCompletion) (r : RandomCompletion)
    {clockEvents : List Discv5.ShellNow.X86_64.Linux.Observation}
    (done : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) child clockEvents)
    {events : List Observation} (segment : Replay r s.rip (continuation s) (output s) child events reached) :
    ∃ terminal rest, Replay r s.rip (continuation s) (output s) reached rest terminal ∧ terminal.rip = continuation s := by
  obtain ⟨terminal, trace, complete⟩ := completed_exists entry clock r
  cases complete with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
    have equal := called.1.unique done.1 called.2 done.2
    obtain ⟨rfl, _⟩ := equal
    rcases segment.compare after with ⟨rest, _, tail⟩ | ⟨rest, _, tail⟩
    · exact ⟨terminal, rest, tail, endPC⟩
    · obtain ⟨rfl, rfl⟩ := tail.at_stop endPC
      exact ⟨_, [], .done _, endPC⟩

theorem completed_status {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace) :
    t.regs.rax = (if Discv5.ShellNow.reference clock.reply = 0#64 then 8#64
      else if r.reply.full then 0#64 else 8#64) ∧
      t.regs.rsp = s.regs.rsp + 8#64 := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨expected, expectedTrace, done, value, stack⟩ := zero_result entry clock r zero
    obtain ⟨rfl, _⟩ := run.unique entry done
    simp [zero, value, stack]
  · obtain ⟨expected, expectedTrace, done, value, stack⟩ := positive_result entry clock r zero
    obtain ⟨rfl, _⟩ := run.unique entry done
    simp [zero, value, stack]

theorem completed_saved {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace) :
    ∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨expected, expectedTrace, done, _, _, saved⟩ := zero_result entry clock r zero
    obtain ⟨rfl, _⟩ := run.unique entry done
    exact saved.1
  · obtain ⟨expected, expectedTrace, done, _, _, saved, _, _, _, _, _⟩ := positive_result entry clock r zero
    obtain ⟨rfl, _⟩ := run.unique entry done
    exact saved

theorem completed_output {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace)
    (nonzero : Discv5.ShellNow.reference clock.reply ≠ 0#64) :
    t.mem.readSize .q (output s) = Discv5.ShellNow.reference clock.reply ∧
      ∀ i < r.reply.bytes.length, t.mem.read (output s + 8#64 + BitVec.ofNat 64 i) = r.reply.bytes[i]!.toBitVec := by
  obtain ⟨expected, expectedTrace, done, _, _, _, stamp, payload, _, _, _⟩ := positive_result entry clock r nonzero
  obtain ⟨rfl, _⟩ := run.unique entry done
  exact ⟨stamp, payload⟩

theorem completed_frame {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace) :
    (∀ a, ¬(frame s.regs.rsp).Contains a → ¬(tick s).Contains a → t.mem.read a = s.mem.read a) ∧
    (Discv5.ShellNow.reference clock.reply = 0#64 → ∀ a, ¬(frame s.regs.rsp).Contains a → t.mem.read a = s.mem.read a) := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨expected, expectedTrace, done, _, _, _, frame, _, _⟩ := zero_result entry clock r zero
    obtain ⟨rfl, _⟩ := run.unique entry done
    exact ⟨fun a outside _ => frame a outside, fun _ => frame⟩
  · obtain ⟨expected, expectedTrace, done, _, _, _, _, _, frame, _, _⟩ := positive_result entry clock r zero
    obtain ⟨rfl, _⟩ := run.unique entry done
    exact ⟨frame, fun h => (zero h).elim⟩

theorem completed_bound {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace) : trace.length ≤ 47 := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨expected, expectedTrace, done, _, _, _, _, bound, _⟩ := zero_result entry clock r zero
    obtain ⟨_, rfl⟩ := run.unique entry done
    exact bound
  · obtain ⟨expected, expectedTrace, done, _, _, _, _, _, _, bound, _⟩ := positive_result entry clock r zero
    obtain ⟨_, rfl⟩ := run.unique entry done
    exact bound

theorem before_bound {g : Grants} {s reached : Cpu} (entry : Entry g s) (r : RandomCompletion)
    {events : List Observation} (segment : Replay r s.rip (continuation s) (output s) s events reached) :
    events.length ≤ 10 := by
  have canonical := prepare entry r
  rcases segment.compare canonical with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · have size := congrArg List.length equal
    simp [prologueTrace, List.length_append] at size
    omega
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry (child_pc s)
    simp [prologueTrace] at equal
    rw [equal]
    simp

theorem completed_random_events {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace) :
    (trace.before ++ trace.after).filterMap Observation.random =
      if Discv5.ShellNow.reference clock.reply = 0#64 then [] else [expectedRandom s r] := by
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨expected, expectedTrace, done, _, _, _, _, _, calls⟩ := zero_result entry clock r zero
    obtain ⟨_, rfl⟩ := run.unique entry done
    simpa [zero] using calls
  · obtain ⟨expected, expectedTrace, done, _, _, _, _, _, _, _, calls⟩ := positive_result entry clock r zero
    obtain ⟨_, rfl⟩ := run.unique entry done
    simpa [zero] using calls

end Discv5.ShellClock.X86_64.Linux
