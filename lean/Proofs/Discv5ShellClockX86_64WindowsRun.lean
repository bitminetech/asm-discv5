import Requirements.Discv5ShellClockX86_64Windows
import Proofs.Discv5ShellClockX86_64WindowsEpilogue
import Proofs.Discv5ShellClockX86_64WindowsRandomBytes

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)
open Discv5.Bucket.X86_64 (spillAddress spillRegister)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem completed_exists {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) (clock : Completion) (random : RandomCompletion)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements) :
    ∃ t trace, Completed s clockAPI rngAPI clock random t trace ∧ Result s t clock random ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ k < 6, t.regs.get (spillRegister k) = s.regs.get (spillRegister k)) ∧
      (∀ a, ¬(frame s.regs.rsp).Contains a → ¬(childFrame s.regs.rsp).Contains a →
        ¬(tick s).Contains a → t.mem.read a = s.mem.read a) ∧ trace.length ≤ 46 ∧ trace.after.length ≤ 25 ∧
      (trace.before ++ trace.after).filterMap Observation.random = [expectedRandom s random] := by
  obtain ⟨child, events, finished, childBound, _, _⟩ := child_checked entry clock checked
  have facts := child_preserved entry clock checked finished
  have prot : Protected s child := by
    intro a outsideFrame outsideChild
    exact facts.2.2.2.2.2.2 a outsideChild outsideFrame
  have code : CodeStable s child := by
    intro a inside
    have apart (r : Region) (hr : r ∈ [frame s.regs.rsp, childFrame s.regs.rsp, tick s]) : ¬ r.Contains a :=
      (entry.stable r hr (text s.rip) (by simp)) a inside
    exact prot a (apart _ (by simp)) (apart _ (by simp))
  have nopsRun := nops entry random facts.1 code facts.2.1 5 (by decide)
  have storeRun := output_step entry random facts.1 facts.2.2.2.1 code
  have setupRun := setup entry random facts.1 facts.2.2.2.1 code
  have callRun := rng_call_step entry random facts.1 code
  have importRun := import_step entry random facts.1 facts.2.2.1 prot
  have randomRun := random_step entry random facts.1
  let u := returned rngAPI random s child
  have ufacts := returned_facts rngAPI random s child facts.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2.1
  have ustable : CodeStable s u := returned_stable entry random facts.1 facts.2.2.1 prot
  have retMem : u.mem.readSize .q s.regs.rsp = continuation s := rng_return_memory entry checked finished random
  have saved : ∀ k < 6, u.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k) := by
    intro k hk
    rw [returned_rng_saved_word entry random facts.1 facts.2.2.1 hk]
    exact child_saved_word entry checked finished hk
  have sp : u.regs.rsp = spillAddress s 11 := by simpa [spillAddress] using ufacts.2.2.1
  have condition : Cc.ne.eval (tested s u).flags = (!(random.status == 0#32)) :=
    status_condition s u random.status ufacts.2.2.2.2.2
  by_cases success : random.status = 0
  · have select := status_branch entry random ufacts.1 ufacts.2.1 ustable false (by simpa [success] using condition)
    have clear := clear_replay entry random ufacts.1 ustable
    let v := cleared s u
    have vpc : v.rip = pcAt s.rip 24 := rfl
    have vsp : v.regs.rsp = spillAddress s 11 := sp
    have vlive : v.ms = none := ufacts.1
    have vstable : CodeStable s v := ustable
    have vret : v.mem.readSize .q s.regs.rsp = continuation s := retMem
    have vsaved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k) := saved
    obtain ⟨tail, out, ep, tailBound, tailEvents, outPC, outSP, outStatus, memory, outSaved⟩ :=
      epilogue entry random vpc vsp vlive vstable vret vsaved
    have value : v.regs.rbp = 0#64 := by simp [v, cleared, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, Size.mask]
    refine ⟨out, _, .returned (prepare entry random) (child_pc s) finished
      (nopsRun.append (storeRun.append (setupRun.append (callRun.append (importRun.append (randomRun.append (select.append (clear.append ep)))))))) outPC,
      ?_, outPC, outSP, outSaved, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [success, value] using outStatus
      · rw [memory]
        exact (random_timestamp entry random facts.1 facts.2.2.1).trans facts.2.2.2.2.2.1
      · intro i hi
        rw [memory]
        exact random_payload rngAPI random facts.1 i hi
      · intro i lower upper
        rw [memory]
        exact random_untouched entry checked finished random i lower upper
    · intro a outer childOuter tickOuter
      rw [memory]
      change (returned rngAPI random s child).mem.read a = _
      rw [returned_memory entry random facts.1 facts.2.2.1 outer tickOuter]
      exact prot a outer childOuter
    · simp [Transcript.length, prologueTrace, nopTrace, List.length_append, tailBound]
      omega
    · simp [nopTrace, List.length_append, tailBound]
    · simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, observe_random_none,
        Option.elim, List.nil_append]
      simp [prologueTrace, prologueEvent, nopTrace, nopEvent, observe_random_none, tailEvents, randomEvent,
        expectedRandom, ready, called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops,
        Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.writeMem, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
        facts.2.2.1, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · have failure : random.status ≠ 0#32 := success
    have neq : (random.status == 0#32) = false := by
      exact Bool.eq_false_iff.mpr (by simpa using failure)
    have select := status_branch entry random ufacts.1 ufacts.2.1 ustable true (by simpa [neq] using condition)
    let v := statusBranch s u true
    have vpc : v.rip = pcAt s.rip 24 := rfl
    have vsp : v.regs.rsp = spillAddress s 11 := sp
    have vlive : v.ms = none := ufacts.1
    have vstable : CodeStable s v := ustable
    have vret : v.mem.readSize .q s.regs.rsp = continuation s := retMem
    have vsaved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k) := saved
    obtain ⟨tail, out, ep, tailBound, tailEvents, outPC, outSP, outStatus, memory, outSaved⟩ :=
      epilogue entry random vpc vsp vlive vstable vret vsaved
    have value : v.regs.rbp = 8#64 := ufacts.2.2.2.2.1
    refine ⟨out, _, .returned (prepare entry random) (child_pc s) finished
      (nopsRun.append (storeRun.append (setupRun.append (callRun.append (importRun.append (randomRun.append (select.append ep))))))) outPC,
      ?_, outPC, outSP, outSaved, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [failure, value] using outStatus
      · rw [memory]
        exact (random_timestamp entry random facts.1 facts.2.2.1).trans facts.2.2.2.2.2.1
      · intro i hi
        rw [memory]
        exact random_payload rngAPI random facts.1 i hi
      · intro i lower upper
        rw [memory]
        exact random_untouched entry checked finished random i lower upper
    · intro a outer childOuter tickOuter
      rw [memory]
      change (returned rngAPI random s child).mem.read a = _
      rw [returned_memory entry random facts.1 facts.2.2.1 outer tickOuter]
      exact prot a outer childOuter
    · simp [Transcript.length, prologueTrace, nopTrace, List.length_append, tailBound]
      omega
    · simp [nopTrace, List.length_append, tailBound]
    · simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, observe_random_none,
        Option.elim, List.nil_append]
      simp [prologueTrace, prologueEvent, nopTrace, nopEvent, observe_random_none, tailEvents, randomEvent,
        expectedRandom, ready, called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops,
        Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.writeMem, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
        facts.2.2.1, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Discv5.ShellClock.X86_64.Windows
