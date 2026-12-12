import Proofs.Discv5ShellClockX86_64WindowsVectors

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def popExpected (s : Cpu) : List Observation :=
  [⟨s.rip + 71#64, 2, some (spillAddress s 6, 8), none, none⟩,
   ⟨s.rip + 73#64, 2, some (spillAddress s 5, 8), none, none⟩,
   ⟨s.rip + 75#64, 2, some (spillAddress s 4, 8), none, none⟩,
   ⟨s.rip + 77#64, 2, some (spillAddress s 3, 8), none, none⟩,
   ⟨s.rip + 79#64, 1, some (spillAddress s 2, 8), none, none⟩,
   ⟨s.rip + 80#64, 1, some (spillAddress s 1, 8), none, none⟩]

theorem pop_trace_exact (s u : Cpu) (pc : u.rip = pcAt s.rip 26)
    (sp : u.regs.rsp = spillAddress s 6) (live : u.ms = none) : popTrace u 6 = popExpected s := by
  have h0 := pop_properties s u pc sp live 0 (by decide)
  have h1 := pop_properties s u pc sp live 1 (by decide)
  have h2 := pop_properties s u pc sp live 2 (by decide)
  have h3 := pop_properties s u pc sp live 3 (by decide)
  have h4 := pop_properties s u pc sp live 4 (by decide)
  have h5 := pop_properties s u pc sp live 5 (by decide)
  simp [popTrace, popExpected, popLength, h0.2.2.1, h0.2.2.2, h1.2.2.1, h1.2.2.2,
    h2.2.2.1, h2.2.2.2, h3.2.2.1, h3.2.2.2, h4.2.2.1, h4.2.2.2,
    h5.2.2.1, h5.2.2.2, pcAt, offset, offsets]

def returnExpected (s : Cpu) : List Observation :=
  [⟨s.rip + 64#64, 3, none, none, none⟩, ⟨s.rip + 67#64, 4, none, none, none⟩] ++
    popExpected s ++ [⟨s.rip + 81#64, 1, some (s.regs.rsp, 8), none, none⟩]

theorem epilogue_trace {g : Discv5.ShellNow.X86_64.Windows.Grants} {clockAPI rngAPI : Val} {s u t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (r : RandomCompletion) (pc : u.rip = pcAt s.rip 24) (sp : u.regs.rsp = spillAddress s 11)
    (live : u.ms = none) (stable : CodeStable s u) (ret : u.mem.readSize .q s.regs.rsp = continuation s)
    {trace : List Observation} (run : Replay r rngAPI s.rip (continuation s) (output s) u trace t)
    (atReturn : t.rip = continuation s) : trace = returnExpected s := by
  let v := stackAdjusted s u
  have pcV : v.rip = pcAt s.rip 26 := rfl
  have spV : v.regs.rsp = spillAddress s 6 := by simp [v, stackAdjusted, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView]
  have liveV : v.ms = none := live
  have stableV : CodeStable s v := stable
  have memV : v.mem.readSize .q s.regs.rsp = continuation s := ret
  have prep := epilogue_setup entry r pc sp live stable
  have pops := pop_replay entry r pcV spV liveV stableV 6 (by decide)
  have last := return_replay entry r pcV spV liveV stableV memV
  have all := prep.append (pops.append last)
  have atEnd : (epilogueReturned s v).rip = continuation s := rfl
  have eq := (run.unique_stop entry all atReturn atEnd).2
  rw [eq]
  have stack : (popState v 6).regs.rsp = s.regs.rsp := by
    have prop := pop_properties s v pcV spV liveV 6 (by decide)
    simpa [spillAddress] using prop.2.2.1
  rw [pop_trace_exact s v pcV spV liveV]
  have endPC := (pop_properties s v pcV spV liveV 6 (by decide)).2.2.2
  have o1 : observe u (instruction 24) = ⟨u.rip, 3, none, none, none⟩ := rfl
  have o2 : observe (statusMoved s u) (instruction 25) = ⟨(statusMoved s u).rip, 4, none, none, none⟩ := rfl
  have o3 : observe (popState v 6) (instruction 32) = ⟨(popState v 6).rip, 1, some ((popState v 6).regs.rsp,8), none, none⟩ := rfl
  rw [o1, o2, o3, pc, endPC, stack]
  rfl


def afterExpected (s : Cpu) (rngAPI : Val) (r : RandomCompletion) : List Observation :=
  nopTrace s.rip 5 ++ [⟨s.rip+32#64,3,none,some (output s,8),none⟩,
   ⟨s.rip+35#64,2,none,none,none⟩, ⟨s.rip+37#64,4,none,none,none⟩,
   ⟨s.rip+41#64,6,none,none,none⟩, ⟨s.rip+47#64,6,none,none,none⟩,
   ⟨s.rip+53#64,5,none,some (spillAddress s 12,8),none⟩,
   ⟨(rngThunk s.rip).base,6,some ((rngSlot s.rip).base,8),none,none⟩,
   ⟨rngAPI,0,none,none,some (expectedRandom s r)⟩,
   ⟨s.rip+58#64,2,none,none,none⟩, ⟨s.rip+60#64,2,none,none,none⟩] ++
   (if r.status = 0 then [⟨s.rip+62#64,2,none,none,none⟩] else []) ++ returnExpected s

theorem after_trace {g : Discv5.ShellNow.X86_64.Windows.Grants} {clockAPI rngAPI : Val} {s child t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (clock : Discv5.ShellNow.X86_64.Windows.Completion) (random : RandomCompletion)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {clockEvents : List Discv5.ShellNow.X86_64.Windows.Observation}
    (finished : Discv5.ShellNow.X86_64.Windows.Finished clockAPI clock (childEntry s) child clockEvents)
    {events : List Observation} (run : Replay random rngAPI s.rip (continuation s) (output s) child events t)
    (endPC : t.rip = continuation s) : events = afterExpected s rngAPI random := by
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
  have o15 (z : Cpu) : observe z (instruction 15) = ⟨z.rip,3,none,some (z.regs.rbx,8),none⟩ := rfl
  have o16 (z : Cpu) : observe z (instruction 16) = ⟨z.rip,2,none,none,none⟩ := rfl
  have o17 (z : Cpu) : observe z (instruction 17) = ⟨z.rip,4,none,none,none⟩ := rfl
  have o18 (z : Cpu) : observe z (instruction 18) = ⟨z.rip,6,none,none,none⟩ := rfl
  have o19 (z : Cpu) : observe z (instruction 19) = ⟨z.rip,6,none,none,none⟩ := rfl
  have o20 (z : Cpu) : observe z (instruction 20) = ⟨z.rip,5,none,some (z.regs.rsp-8,8),none⟩ := rfl
  have o21 (z : Cpu) : observe z (instruction 21) = ⟨z.rip,2,none,none,none⟩ := rfl
  have o22 (z : Cpu) : observe z (instruction 22) = ⟨z.rip,2,none,none,none⟩ := rfl
  have o23 (z : Cpu) : observe z (instruction 23) = ⟨z.rip,2,none,none,none⟩ := rfl
  have oi (z : Cpu) : observe z importInstruction = ⟨z.rip,6,some (z.rip+6+5314,8),none,none⟩ := rfl
  have randEvent : randomEvent random (ready rngAPI s child) = ⟨rngAPI,0,none,none,some (expectedRandom s random)⟩ := by
    simp [randomEvent, expectedRandom, ready, called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops,
      Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.writeMem, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
      facts.2.2.1, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  by_cases success : random.status = 0
  · have select := status_branch entry random ufacts.1 ufacts.2.1 ustable false (by simpa [success] using condition)
    have clear := clear_replay entry random ufacts.1 ustable
    let v := cleared s u
    have vpc : v.rip = pcAt s.rip 24 := rfl
    have vsp : v.regs.rsp = spillAddress s 11 := sp
    have vlive : v.ms = none := ufacts.1
    have vstable : CodeStable s v := ustable
    have vret : v.mem.readSize .q s.regs.rsp = continuation s := retMem
    have vsaved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := saved
    obtain ⟨tail, out, ep, _, _, outPC, _, _, _, _⟩ := epilogue entry random vpc vsp vlive vstable vret vsaved
    have epiEq := epilogue_trace entry random vpc vsp vlive vstable vret ep outPC
    have all := nopsRun.append (storeRun.append (setupRun.append (callRun.append (importRun.append (randomRun.append (select.append (clear.append ep)))))))
    have eq := (run.unique_stop entry all endPC outPC).2
    rw [eq, epiEq]
    simp only [o15,o16,o17,o18,o19,o20,o21,o22,o23,oi,randEvent]
    simp [afterExpected, success, afterNops, stored, zeroHandle, argPointer, argLength, argFlags, called, ready,
      tested, statusBranch, Cpu.setReg, Cpu.setRip, Cpu.push, Cpu.writeMem, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, Fin.ofNat,
      facts.2.1, facts.2.2.1, facts.2.2.2.1, ufacts.2.1, sp, spillAddress,
      pcAt, offsets, rngThunk, rngSlot, BitVec.sub_eq_add_neg, BitVec.add_assoc, List.append_assoc]
    decide +kernel
  · have failure : random.status ≠ 0#32 := success
    have neq : (random.status == 0#32) = false := by exact Bool.eq_false_iff.mpr (by simpa using failure)
    have select := status_branch entry random ufacts.1 ufacts.2.1 ustable true (by simpa [neq] using condition)
    let v := statusBranch s u true
    have vpc : v.rip = pcAt s.rip 24 := rfl
    have vsp : v.regs.rsp = spillAddress s 11 := sp
    have vlive : v.ms = none := ufacts.1
    have vstable : CodeStable s v := ustable
    have vret : v.mem.readSize .q s.regs.rsp = continuation s := retMem
    have vsaved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := saved
    obtain ⟨tail, out, ep, _, _, outPC, _, _, _, _⟩ := epilogue entry random vpc vsp vlive vstable vret vsaved
    have epiEq := epilogue_trace entry random vpc vsp vlive vstable vret ep outPC
    have all := nopsRun.append (storeRun.append (setupRun.append (callRun.append (importRun.append (randomRun.append (select.append ep))))))
    have eq := (run.unique_stop entry all endPC outPC).2
    rw [eq, epiEq]
    simp only [o15,o16,o17,o18,o19,o20,o21,o22,oi,randEvent]
    simp [afterExpected, failure, afterNops, stored, zeroHandle, argPointer, argLength, argFlags, called, ready,
      tested, statusBranch, Cpu.setReg, Cpu.setRip, Cpu.push, Cpu.writeMem, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, Fin.ofNat,
      facts.2.1, facts.2.2.1, facts.2.2.2.1, ufacts.2.1, sp, spillAddress,
      pcAt, offsets, rngThunk, rngSlot, BitVec.sub_eq_add_neg, BitVec.add_assoc, List.append_assoc]
    decide +kernel

def beforeExpected (s : Cpu) : List Observation :=
  prologueTrace s 6 ++ [observe (afterPush s 6) (instruction 6), observe (allocated s) (instruction 7),
    observe (savedOutput s) (instruction 8), ⟨s.rip + 22#64, 5, none, some (spillAddress s 12, 8), none⟩]

theorem completed_traces {g : Discv5.ShellNow.X86_64.Windows.Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (clock : Discv5.ShellNow.X86_64.Windows.Completion) (r : RandomCompletion)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) :
    trace.before = beforeExpected s ∧ trace.after = afterExpected s rngAPI r := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, beforeEq⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    exact ⟨beforeEq, after_trace entry clock r checked called after endPC⟩

end Discv5.ShellClock.X86_64.Windows
