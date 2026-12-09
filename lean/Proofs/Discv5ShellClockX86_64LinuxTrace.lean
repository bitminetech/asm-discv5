import Proofs.Discv5ShellClockX86_64LinuxPeer

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def popExpected (s : Cpu) : List Observation :=
  [⟨s.rip + 68#64, 2, some (spillAddress s 6, 8), none, none⟩,
   ⟨s.rip + 70#64, 2, some (spillAddress s 5, 8), none, none⟩,
   ⟨s.rip + 72#64, 2, some (spillAddress s 4, 8), none, none⟩,
   ⟨s.rip + 74#64, 2, some (spillAddress s 3, 8), none, none⟩,
   ⟨s.rip + 76#64, 1, some (spillAddress s 2, 8), none, none⟩,
   ⟨s.rip + 77#64, 1, some (spillAddress s 1, 8), none, none⟩]

theorem pop_trace_exact (s u : Cpu) (pc : u.rip = pcAt s.rip 23)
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
  [⟨s.rip + 61#64, 3, none, none, none⟩, ⟨s.rip + 64#64, 4, none, none, none⟩] ++
    popExpected s ++ [⟨s.rip + 78#64, 1, some (s.regs.rsp, 8), none, none⟩]

theorem epilogue_trace {g : Discv5.ShellNow.X86_64.Linux.Grants} {s u t : Cpu} (entry : Entry g s)
    (r : RandomCompletion) (pc : u.rip = pcAt s.rip 21) (sp : u.regs.rsp = spillAddress s 7)
    (live : u.ms = none) (stable : CodeStable s u) (ret : u.mem.readSize .q s.regs.rsp = continuation s)
    {trace : List Observation} (run : Replay r s.rip (continuation s) (output s) u trace t)
    (atReturn : t.rip = continuation s) : trace = returnExpected s := by
  let v := stackAdjusted s u
  have pcV : v.rip = pcAt s.rip 23 := rfl
  have spV : v.regs.rsp = spillAddress s 6 := by simp [v, stackAdjusted, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView]
  have liveV : v.ms = none := live
  have stableV : CodeStable s v := stable
  have memV : v.mem.readSize .q s.regs.rsp = continuation s := ret
  have prep := epilogue_setup entry r pc sp live stable
  have pops := pop_replay entry r pcV spV liveV stableV 6 (by decide)
  have last := return_replay entry r pcV spV liveV stableV memV
  have all := prep.append (pops.append last)
  have atEnd : (returned s v).rip = continuation s := rfl
  have eq := (run.unique_stop all atReturn atEnd).2
  rw [eq]
  have stack : (popState v 6).regs.rsp = s.regs.rsp := by
    have prop := pop_properties s v pcV spV liveV 6 (by decide)
    simpa [spillAddress] using prop.2.2.1
  rw [pop_trace_exact s v pcV spV liveV]
  have endPC := (pop_properties s v pcV spV liveV 6 (by decide)).2.2.2
  have o1 : observe u 21 = ⟨u.rip, 3, none, none, none⟩ := rfl
  have o2 : observe (statusMoved s u) 22 = ⟨(statusMoved s u).rip, 4, none, none, none⟩ := rfl
  have o3 : observe (popState v 6) 29 = ⟨(popState v 6).rip, 1, some ((popState v 6).regs.rsp,8), none, none⟩ := rfl
  rw [o1, o2, o3, pc, endPC, stack]
  rfl

def zeroExpected (s : Cpu) : List Observation :=
  [⟨s.rip + 27#64, 3, none, none, none⟩, ⟨s.rip + 30#64, 2, none, none, none⟩] ++ returnExpected s

theorem zero_after_trace {g : Discv5.ShellNow.X86_64.Linux.Grants} {s child t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {clockEvents : List Discv5.ShellNow.X86_64.Linux.Observation}
    (finished : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) child clockEvents)
    (zero : Discv5.ShellNow.reference clock.reply = 0#64) {events : List Observation}
    (run : Replay r s.rip (continuation s) (output s) child events t) (endPC : t.rip = continuation s) :
    events = zeroExpected s := by
  have facts := child_returned entry finished
  have stable : CodeStable s child := by
    intro a code
    apply facts.2.2.2.2.2.2 a
    intro hit
    exact (entry.codeApart (frame s.regs.rsp) (by simp)).1 a code hit
  have branch := test_and_branch entry r facts.1 facts.2.1 stable true (by rw [facts.2.2.2.2.2.1, zero]; rfl)
  let v := branched s child true
  have pc : v.rip = pcAt s.rip 21 := rfl
  have sp : v.regs.rsp = spillAddress s 7 := facts.2.2.1
  have live : v.ms = none := facts.1
  have code : CodeStable s v := stable
  have ret : v.mem.readSize .q s.regs.rsp = continuation s := by
    change child.mem.readSize .q s.regs.rsp = continuation s
    exact child_return_memory entry finished
  have saved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
    intro k fit
    exact child_saved_word entry finished fit
  obtain ⟨tail, result, ep, _, _, endResult, _, _, _, _⟩ := epilogue entry r pc sp live code ret saved
  have epiEq := epilogue_trace entry r pc sp live code ret ep endResult
  have eq := (run.unique_stop (branch.append ep) endPC endResult).2
  rw [eq, epiEq]
  have o1 : observe child 10 = ⟨child.rip, 3, none, none, none⟩ := rfl
  have o2 : observe (tested s child) 11 = ⟨(tested s child).rip, 2, none, none, none⟩ := rfl
  rw [o1, o2, facts.2.1]
  rfl

def positiveExpected (s : Cpu) (r : RandomCompletion) : List Observation :=
  [⟨s.rip+27#64,3,none,none,none⟩, ⟨s.rip+30#64,2,none,none,none⟩,
   ⟨s.rip+32#64,3,none,some (output s,8),none⟩,
   ⟨s.rip+35#64,4,none,none,none⟩, ⟨s.rip+39#64,5,none,none,none⟩,
   ⟨s.rip+44#64,2,none,none,none⟩, ⟨s.rip+46#64,5,none,none,none⟩,
   ⟨s.rip+51#64,2,none,none,some (expectedRandom s r)⟩,
   ⟨s.rip+53#64,4,none,none,none⟩, ⟨s.rip+57#64,2,none,none,none⟩] ++
    (if r.reply.full then [⟨s.rip+59#64,2,none,none,none⟩] else []) ++ returnExpected s

theorem positive_after_trace {g : Discv5.ShellNow.X86_64.Linux.Grants} {s child t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {clockEvents : List Discv5.ShellNow.X86_64.Linux.Observation}
    (finished : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) child clockEvents)
    (nonzero : Discv5.ShellNow.reference clock.reply ≠ 0#64) {events : List Observation}
    (run : Replay r s.rip (continuation s) (output s) child events t) (endPC : t.rip = continuation s) :
    events = positiveExpected s r := by
  have facts := child_returned entry finished
  have stable : CodeStable s child := by
    intro a code
    apply facts.2.2.2.2.2.2 a
    intro hit
    exact (entry.codeApart (frame s.regs.rsp) (by simp)).1 a code hit
  have test := test_and_branch entry r facts.1 facts.2.1 stable false (by simp [facts.2.2.2.2.2.1, nonzero])
  have store := output_step entry r facts.1 facts.2.2.2.1 stable
  have args := setup entry r facts.1 facts.2.2.2.1 stable
  have call := random_step entry r facts.1 stable
  let u := completeRandom r (argNumber s child)
  have uLive : u.ms = none := facts.1
  have uStable : CodeStable s u := random_stable entry r facts.1 stable
  have uPC : u.rip = pcAt s.rip 18 := by
    simp [u, completeRandom, argNumber, Cpu.setRip, pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have uSP : u.regs.rsp = spillAddress s 7 := by
    simpa [u, completeRandom, argNumber, argFlags, argLength, argPointer, stored, branched, tested,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView] using facts.2.2.1
  have uRet : u.mem.readSize .q s.regs.rsp = continuation s := random_return_memory entry finished r
  have o10 (z : Cpu) : observe z 10 = ⟨z.rip,3,none,none,none⟩ := rfl
  have o11 (z : Cpu) : observe z 11 = ⟨z.rip,2,none,none,none⟩ := rfl
  have o13 (z : Cpu) : observe z 13 = ⟨z.rip,4,none,none,none⟩ := rfl
  have o14 (z : Cpu) : observe z 14 = ⟨z.rip,5,none,none,none⟩ := rfl
  have o15 (z : Cpu) : observe z 15 = ⟨z.rip,2,none,none,none⟩ := rfl
  have o16 (z : Cpu) : observe z 16 = ⟨z.rip,5,none,none,none⟩ := rfl
  have o18 (z : Cpu) : observe z 18 = ⟨z.rip,4,none,none,none⟩ := rfl
  have o19 (z : Cpu) : observe z 19 = ⟨z.rip,2,none,none,none⟩ := rfl
  have o20 (z : Cpu) : observe z 20 = ⟨z.rip,2,none,none,none⟩ := rfl
  have o12 (z : Cpu) : observe z 12 = ⟨z.rip,3,none,some (z.regs.rbx,8),none⟩ := rfl
  by_cases full : r.reply.full
  · have status : u.regs.rax = 32#64 := (random_status_eq_full r.reply).mpr full
    have select := status_branch entry r uLive uPC uStable false (by simp [status])
    have clear := clear_replay entry r uLive uStable
    let v := cleared s u
    have pc : v.rip = pcAt s.rip 21 := rfl
    have sp : v.regs.rsp = spillAddress s 7 := uSP
    have live : v.ms = none := uLive
    have code : CodeStable s v := uStable
    have ret : v.mem.readSize .q s.regs.rsp = continuation s := uRet
    have saved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
      intro k fit
      exact random_saved_word entry finished r fit
    obtain ⟨tail, result, ep, _, _, endResult, _, _, _, _⟩ := epilogue entry r pc sp live code ret saved
    have epiEq := epilogue_trace entry r pc sp live code ret ep endResult
    have all := test.append (store.append (args.append (call.append (select.append (clear.append ep)))))
    have eq := (run.unique_stop all endPC endResult).2
    rw [eq, epiEq]
    simp only [o10, o11, o12, o13, o14, o15, o16, o18, o19, o20]
    simp [positiveExpected, full, randomEvent, expectedRandom, tested, stored, branched,
      argPointer, argLength, argFlags, argNumber, completeRandom, compared, statusBranch,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc, Size.mask, facts.2.1, facts.2.2.2.1, uPC,
      pcAt, offset, offsets, width, lengths, callSlot, Fin.ofNat, List.append_assoc]
    decide +kernel
  · have status : u.regs.rax ≠ 32#64 := fun h => full ((random_status_eq_full r.reply).mp h)
    have select := status_branch entry r uLive uPC uStable true (by simp [status])
    let v := statusBranch s u true
    have pc : v.rip = pcAt s.rip 21 := rfl
    have sp : v.regs.rsp = spillAddress s 7 := uSP
    have live : v.ms = none := uLive
    have code : CodeStable s v := uStable
    have ret : v.mem.readSize .q s.regs.rsp = continuation s := uRet
    have saved : ∀ k < 6, v.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (Discv5.Bucket.X86_64.spillRegister k) := by
      intro k fit
      exact random_saved_word entry finished r fit
    obtain ⟨tail, result, ep, _, _, endResult, _, _, _, _⟩ := epilogue entry r pc sp live code ret saved
    have epiEq := epilogue_trace entry r pc sp live code ret ep endResult
    have all := test.append (store.append (args.append (call.append (select.append ep))))
    have eq := (run.unique_stop all endPC endResult).2
    rw [eq, epiEq]
    simp only [o10, o11, o12, o13, o14, o15, o16, o18, o19, o20]
    simp [positiveExpected, full, randomEvent, expectedRandom, tested, stored, branched,
      argPointer, argLength, argFlags, argNumber, completeRandom, compared, statusBranch,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc, Size.mask, facts.2.1, facts.2.2.2.1, uPC,
      pcAt, offset, offsets, width, lengths, callSlot, Fin.ofNat, List.append_assoc]
    decide +kernel

def beforeExpected (s : Cpu) : List Observation :=
  prologueTrace s 6 ++ [observe (afterPush s 6) 6, observe (allocated s) 7,
    observe (savedOutput s) 8, ⟨s.rip + 22#64, 5, none, some (spillAddress s 8, 8), none⟩]

theorem completed_traces {g : Discv5.ShellNow.X86_64.Linux.Grants} {s t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {trace : Transcript} (run : Completed s clock r t trace) :
    trace.before = beforeExpected s ∧
      trace.after = if Discv5.ShellNow.reference clock.reply = 0#64 then zeroExpected s else positiveExpected s r := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, beforeEq⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
    refine ⟨beforeEq, ?_⟩
    by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
    · simpa [zero] using zero_after_trace entry clock r called zero after endPC
    · simpa [zero] using positive_after_trace entry clock r called zero after endPC

end Discv5.ShellClock.X86_64.Linux
