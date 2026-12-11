import Equal.Discv5ShellNowLinuxRISCV64

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

private theorem return_fullRegisters {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (rf : Registers) (live : Cursor place initial 16 rf s)
    (saved : rf .ra = link initial) :
    ∃ t, Replay place c (pc initial) (sp initial) (link initial) s (returnTrace (pc initial)) t ∧
      t.regs.get? .PC = some (link initial) ∧ ∃ known, agrees t known := by
  have epilogue := step_register (c := c) entry 16 17 rf live (by decide) (straight_to _ _ _ rfl)
    .stack (rf .stack + 16#64) (by decide)
    (run_add _ _ (putNext_agrees live.known _) .stack .stack 16)
  obtain ⟨atRet, _, epilogueRun⟩ := epilogue
  let restored := put (GPR.stack.write (put s .nextPC (straight (pc initial) 16)) (rf .stack + 16#64))
    .PC (sitePC (pc initial) 17)
  let ready := put restored .nextPC (straight (pc initial) 17)
  let jumped := put ready .nextPC (link initial)
  let out := put jumped .PC (link initial)
  have stageStable := atRet.stable.trans (put_stable restored .nextPC (straight (pc initial) 17) rfl)
  have stageKnown := putNext_agrees atRet.known (straight (pc initial) 17)
  have ra : ready.regs.get? .x1 = some (link initial) := by
    have fromReg := stageKnown .ra
    simpa [setReg, saved, GPR.read] using fromReg
  have profile := entry.ram.profile ready stageStable
  have effect := run_link_return ready (link initial) (straight (pc initial) 17)
    ra (read_put restored .nextPC _) entry.returnAligned profile.1 profile.2.1
  have returned := replay_next (c := c) entry 17 _ atRet (by decide) (link initial) effect
    (read_put ready .nextPC _)
  let updated := putPC_agrees (putNext_agrees stageKnown (link initial)) (link initial)
  exact ⟨out, epilogueRun.append returned, read_put _ _ _, _, updated⟩

private theorem completed_fullRegisters_exists {place : Placement} {initial : Machine} (entry : Entry place initial)
    (c : ClockCompletion) : ∃ final trace, finished place c initial final trace ∧ ∃ known, agrees final known := by
  obtain ⟨ready, rf, atTrap, number, clockId, buffer, stack, saved, zero, _, before⟩ :=
    run_prologue entry c
  obtain ⟨completion, trapped⟩ := clock_at (c := c) entry atTrap number clockId buffer
  obtain ⟨tested, rf', testedAt, testedZero, _, testedLink, testedStack, testedMem, checked⟩ :=
    run_test entry c _ completion (by simp [setReg, zero]) (by simp [setReg])
      (by simp [setReg, stack]) (by simp [setReg, saved])
  have setup := before.append (trapped.append checked)
  have finishResult (s : Machine) (r : Registers)
      (atExit : Cursor place initial 16 r s) (exitRA : r .ra = link initial)
      (body : Replay place c (pc initial) (sp initial) (link initial) tested
        (bodyTrace (pc initial) (sp initial) c) s) :
      ∃ final trace, finished place c initial final trace ∧ ∃ known, agrees final known := by
    obtain ⟨t, tail, atLink, registers⟩ := return_fullRegisters entry c r atExit exitRA
    exact ⟨t, _, ⟨setup.append (body.append tail), atLink⟩, registers⟩
  cases outcome : c.reply with
  | time sample =>
    have yes : Cursor place initial 8 rf' tested := by simpa only [outcome, selectedSlot] using testedAt
    obtain ⟨sec, nsec⟩ := successful_timespec
      (s := put ready .nextPC (straight (pc initial) 4)) entry c sample outcome (sitePC (pc initial) 5)
    have view : stackView place tested =
        stackView place (completeClock place (timespec (sp initial)).base (sitePC (pc initial) 5) c
          (put ready .nextPC (straight (pc initial) 4))) := by unfold stackView; rw [testedMem]
    obtain ⟨out, r, exit, _, exitRA, _, _, body⟩ :=
      run_success entry c sample rf' yes testedZero testedStack testedLink (view ▸ sec) (view ▸ nsec)
    exact finishResult out r exit exitRA
      (by simpa only [bodyTrace, outcome] using body)
  | error errno positive valid =>
    have no : Cursor place initial 16 rf' tested := by simpa only [outcome, selectedSlot] using testedAt
    exact finishResult tested rf' no testedLink
      (by simpa only [bodyTrace, outcome] using Replay.done tested)

theorem completed_fullRegisters {place : Placement} {initial final : Machine} {trace : List Observation}
    {c : ClockCompletion} (entry : Entry place initial) (done : finished place c initial final trace) :
    ∃ known, agrees final known := by
  obtain ⟨other, _, execution, known⟩ := completed_fullRegisters_exists entry c
  have same := (done.1.unique execution.1 done.2 execution.2).1
  exact same ▸ known

end Discv5.ShellNow.LinuxRISCV64
