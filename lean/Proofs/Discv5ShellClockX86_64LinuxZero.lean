import Proofs.Discv5ShellClockX86_64LinuxEpilogue

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem zero_result {g : Grants} {s : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (random : RandomCompletion)
    (zero : Discv5.ShellNow.reference clock.reply = 0#64) :
    ∃ t trace, Completed s clock random t trace ∧ t.regs.rax = 8#64 ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k)) ∧
      (∀ a, ¬(frame s.regs.rsp).Contains a → t.mem.read a = s.mem.read a) ∧ trace.length ≤ 47 ∧ (trace.before ++ trace.after).filterMap Observation.random = [] := by
  obtain ⟨child, events, finished, childBound, _, _, _, _⟩ := checked_child entry clock
  have facts := child_returned entry finished
  have stable : CodeStable s child := by
    intro a code
    apply facts.2.2.2.2.2.2 a
    intro hit
    exact (entry.codeApart (frame s.regs.rsp) (by simp)).1 a code hit
  have branch := test_and_branch entry random facts.1 facts.2.1 stable true (by rw [facts.2.2.2.2.2.1, zero]; rfl)
  let v := branched s child true
  have vpc : v.rip = pcAt s.rip 21 := rfl
  have vsp : v.regs.rsp = spillAddress s 7 := facts.2.2.1
  have vlive : v.ms = none := facts.1
  have vstable : CodeStable s v := stable
  have vret : v.mem.readSize .q s.regs.rsp = continuation s := by
    change child.mem.readSize .q s.regs.rsp = continuation s
    exact child_return_memory entry finished
  have vsaved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
    intro k fit
    exact child_saved_word entry finished fit
  obtain ⟨after, t, epi, bound, clean, ret, sp, value, memory, preserved⟩ := epilogue entry random vpc vsp vlive vstable vret vsaved
  have rbp : v.regs.rbp = 8#64 := facts.2.2.2.2.1
  refine ⟨t, _, .returned (prepare entry random) (child_pc s) finished (branch.append epi) ret, ?_, sp, preserved, ?_, ?_, ?_⟩
  · exact value.trans rbp
  · intro a outside
    rw [memory]
    exact facts.2.2.2.2.2.2 a outside
  · simp [Transcript.length, prologueTrace, List.length_append, bound]
    omega
  · have clean' : ∀ a ∈ after, a.random = none := by simpa using clean
    simp [prologueTrace, prologueEvent, observe, clean']
    exact clean'

end Discv5.ShellClock.X86_64.Linux
