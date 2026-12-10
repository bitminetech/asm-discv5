import Proofs.Discv5ShellClockX86_64MacosEpilogue
import Proofs.Discv5ShellClockX86_64MacosSaved

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem zero_result {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Discv5.ShellNow.X86_64.MacOS.Completion) (random : RandomCompletion)
    (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements) (zero : clockResult clock = 0#64) :
    ∃ t trace, Completed s clockAPI rngAPI clock random t trace ∧ t.regs.rax = 8#64 ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k)) ∧
      (∀ a, ¬(childFrame s.regs.rsp).Contains a → ¬(frame s.regs.rsp).Contains a → t.mem.read a = s.mem.read a) ∧ trace.length ≤ 45 ∧ trace.after.length ≤ 26 ∧ (trace.before ++ trace.after).filterMap Observation.random = [] := by
  obtain ⟨child, events, finished, childBound, _, _⟩ := child_checked entry clock checked
  have facts := child_preserved entry clock checked finished
  have stable : CodeStable s child := by
    intro a code
    apply facts.2.2.2.2.2.2 a
    · intro hit; exact (entry.stable _ (by simp) _ (by simp)) a code hit
    · intro hit; exact (entry.stable _ (by simp) _ (by simp)) a code hit
  have atPC : child.rip = pcAt s.rip 10 := facts.2.1
  have branch := test_and_branch entry random facts.1 atPC stable true (by rw [facts.2.2.2.2.2.1, zero]; rfl)
  let v := branched s child true
  have vpc : v.rip = pcAt s.rip 19 := rfl
  have vsp : v.regs.rsp = spillAddress s 7 := by simpa [spillAddress] using facts.2.2.1
  have vlive : v.ms = none := facts.1
  have vstable : CodeStable s v := stable
  have vret : v.mem.readSize .q s.regs.rsp = continuation s := by
    change child.mem.readSize .q s.regs.rsp = continuation s
    exact child_return_memory entry checked finished
  have vsaved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
    intro k fit
    exact child_saved_word entry checked finished fit
  obtain ⟨after, t, epi, bound, clean, ret, sp, value, memory, preserved⟩ := epilogue entry random vpc vsp vlive vstable vret vsaved
  have rbp : v.regs.rbp = 8#64 := facts.2.2.2.2.1
  refine ⟨t, _, .returned (prepare entry random) (child_pc s) finished (branch.append epi) ret, ?_, sp, preserved, ?_, ?_, ?_, ?_⟩
  · exact value.trans rbp
  · intro a outsideChild outsideFrame
    rw [memory]
    exact facts.2.2.2.2.2.2 a outsideChild outsideFrame
  · simp [Transcript.length, prologueTrace, List.length_append, bound]
    omega
  · simp [List.length_append, bound]
  · have clean' : ∀ a ∈ after, a.random = none := by simpa using clean
    simp [prologueTrace, prologueEvent, observe_random_none, clean']
    exact clean'

end Discv5.ShellClock.X86_64.Macos
