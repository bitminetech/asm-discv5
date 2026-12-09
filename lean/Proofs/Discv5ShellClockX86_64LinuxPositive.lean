import Proofs.Discv5ShellClockX86_64LinuxSelect
import Proofs.Discv5ShellClockX86_64LinuxRandomBytes

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem positive_result {g : Grants} {s : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (random : RandomCompletion)
    (nonzero : Discv5.ShellNow.reference clock.reply ≠ 0#64) :
    ∃ t trace, Completed s clock random t trace ∧
      t.regs.rax = (if random.reply.full then 0#64 else 8#64) ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k)) ∧
      t.mem.readSize .q (output s) = Discv5.ShellNow.reference clock.reply ∧
      (∀ i < random.reply.bytes.length, t.mem.read (output s + 8#64 + BitVec.ofNat 64 i) = random.reply.bytes[i]!.toBitVec) ∧
      (∀ a, ¬(frame s.regs.rsp).Contains a → ¬(tick s).Contains a → t.mem.read a = s.mem.read a) ∧ trace.length ≤ 47 ∧ (trace.before ++ trace.after).filterMap Observation.random = [expectedRandom s random] := by
  obtain ⟨child, events, finished, childBound, _, _, _, _⟩ := checked_child entry clock
  have facts := child_returned entry finished
  have stable : CodeStable s child := by
    intro a code
    apply facts.2.2.2.2.2.2 a
    intro hit
    exact (entry.codeApart (frame s.regs.rsp) (by simp)).1 a code hit
  have test := test_and_branch entry random facts.1 facts.2.1 stable false (by simp [facts.2.2.2.2.2.1, nonzero])
  have store := output_step entry random facts.1 facts.2.2.2.1 stable
  have args := setup entry random facts.1 facts.2.2.2.1 stable
  have call := random_step entry random facts.1 stable
  let u := completeRandom random (argNumber s child)
  have uLive : u.ms = none := facts.1
  have uStable : CodeStable s u := random_stable entry random facts.1 stable
  have uPC : u.rip = pcAt s.rip 18 := by
    simp [u, completeRandom, argNumber, Cpu.setRip, pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have uSP : u.regs.rsp = spillAddress s 7 := by
    simpa [u, completeRandom, argNumber, argFlags, argLength, argPointer, stored, branched, tested,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView] using facts.2.2.1
  have uBP : u.regs.rbp = 8#64 := by
    simpa [u, completeRandom, argNumber, argFlags, argLength, argPointer, stored, branched, tested,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView] using facts.2.2.2.2.1
  have uRet : u.mem.readSize .q s.regs.rsp = continuation s := random_return_memory entry finished random
  by_cases full : random.reply.full
  · have status : u.regs.rax = 32#64 := (random_status_eq_full random.reply).mpr full
    have selected := status_branch entry random uLive uPC uStable false (by simp [status])
    have clear := clear_replay entry random uLive uStable
    let v := cleared s u
    have pc : v.rip = pcAt s.rip 21 := rfl
    have sp : v.regs.rsp = spillAddress s 7 := uSP
    have live : v.ms = none := uLive
    have code : CodeStable s v := uStable
    have ret : v.mem.readSize .q s.regs.rsp = continuation s := uRet
    have saved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
      intro k fit
      exact random_saved_word entry finished random fit
    obtain ⟨tail, t, ep, bound, clean, returned, stack, result, memory, preserved⟩ := epilogue entry random pc sp live code ret saved
    have value : v.regs.rbp = 0#64 := by simp [v, cleared, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, Size.mask]
    refine ⟨t, _, .returned (prepare entry random) (child_pc s) finished
      (test.append (store.append (args.append (call.append (selected.append (clear.append ep)))))) returned, ?_, stack, preserved, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [full, value] using result
    · rw [memory]
      exact (random_timestamp random facts.1).trans facts.2.2.2.2.2.1
    · intro i inside
      rw [memory]
      exact random_payload random facts.1 i inside
    · intro a outsideFrame outsideTick
      rw [memory]
      exact random_memory_outside entry finished random outsideFrame outsideTick
    · simp [Transcript.length, prologueTrace, List.length_append, bound]
      omega
    · have clean' : ∀ a ∈ tail, a.random = none := by simpa using clean
      simp [prologueTrace, prologueEvent, observe, randomEvent, expectedRandom, clean',
        argNumber, argFlags, argLength, argPointer, stored, branched, tested, Cpu.setReg, Cpu.setRip,
        Regs.set, Value.writeView, Value.trunc, Size.mask]
      exact clean'
  · have status : u.regs.rax ≠ 32#64 := fun h => full ((random_status_eq_full random.reply).mp h)
    have selected := status_branch entry random uLive uPC uStable true (by simp [status])
    let v := statusBranch s u true
    have pc : v.rip = pcAt s.rip 21 := rfl
    have sp : v.regs.rsp = spillAddress s 7 := uSP
    have live : v.ms = none := uLive
    have code : CodeStable s v := uStable
    have ret : v.mem.readSize .q s.regs.rsp = continuation s := uRet
    have saved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
      intro k fit
      exact random_saved_word entry finished random fit
    obtain ⟨tail, t, ep, bound, clean, returned, stack, result, memory, preserved⟩ := epilogue entry random pc sp live code ret saved
    refine ⟨t, _, .returned (prepare entry random) (child_pc s) finished
      (test.append (store.append (args.append (call.append (selected.append ep))))) returned, ?_, stack, preserved, ?_, ?_, ?_, ?_, ?_⟩
    · have value : v.regs.rbp = 8#64 := uBP
      simpa [full, value] using result
    · rw [memory]
      exact (random_timestamp random facts.1).trans facts.2.2.2.2.2.1
    · intro i inside
      rw [memory]
      exact random_payload random facts.1 i inside
    · intro a outsideFrame outsideTick
      rw [memory]
      exact random_memory_outside entry finished random outsideFrame outsideTick
    · simp [Transcript.length, prologueTrace, List.length_append, bound]
      omega
    · have clean' : ∀ a ∈ tail, a.random = none := by simpa using clean
      simp [prologueTrace, prologueEvent, observe, randomEvent, expectedRandom, clean',
        argNumber, argFlags, argLength, argPointer, stored, branched, tested, Cpu.setReg, Cpu.setRip,
        Regs.set, Value.writeView, Value.trunc, Size.mask]
      exact clean'

end Discv5.ShellClock.X86_64.Linux
