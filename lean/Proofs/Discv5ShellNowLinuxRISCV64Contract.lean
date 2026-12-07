import Proofs.Discv5ShellNowLinuxRISCV64Success
import Proofs.Discv5ShellNowLinuxRISCV64Return

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def bodyTrace (base stack : Address) (c : ClockCompletion) : List Observation :=
  match c.reply with
  | .time _ => successTrace base stack
  | .error .. => []

def programTrace (base stack : Address) (c : ClockCompletion) : List Observation :=
  prologueTrace base ++ [clockObservation base ⟨113, 1, (timespec stack).base⟩ c] ++
    testTrace base ++ bodyTrace base stack c ++ returnTrace base

structure VerifiedRun (place : Placement) (c : ClockCompletion) (initial final : Machine) : Prop where
  finished : finished place c initial final (programTrace (pc initial) (sp initial) c)
  value : final.regs.get? .x10 = some (reference c.reply)
  stack : final.regs.get? .x2 = initial.regs.get? .x2
  kept : Kept initial final
  memory : final.mem = clockWrites place (timespec (sp initial)).base c.bytes initial.mem
  frame : ∀ a, ¬Owned place (sp initial) a → final.mem[a.toNat]? = initial.mem[a.toNat]?

theorem run_verified {place : Placement} {initial : Machine} (entry : Entry place initial)
    (c : ClockCompletion) : ∃ final, VerifiedRun place c initial final := by
  obtain ⟨ready, rf, atTrap, number, clockId, buffer, stack, saved, zero, unchanged, before⟩ :=
    run_prologue entry c
  obtain ⟨completion, trapped⟩ := clock_at (c := c) entry atTrap number clockId buffer
  obtain ⟨tested, rf', testedAt, testedZero, testedStatus, testedLink, testedStack, testedMem, checked⟩ :=
    run_test entry c _ completion (by simp [setReg, zero]) (by simp [setReg])
      (by simp [setReg, stack]) (by simp [setReg, saved])
  have setup := before.append (trapped.append checked)
  have initialSP : initial.regs.get? .x2 = some (sp initial) := by
    obtain ⟨rs, live⟩ := entry.registers
    have h : initial.regs.get? .x2 = some (rs .stack) := live .stack
    simp [sp, h]
  have testedMemory : tested.mem = clockWrites place (timespec (sp initial)).base c.bytes initial.mem := by
    rw [testedMem]
    change clockWrites place (timespec (sp initial)).base c.bytes ready.mem = _
    rw [unchanged]
  have testedOutside (a : Address) (away : ¬Owned place (sp initial) a) :
      tested.mem[a.toNat]? = initial.mem[a.toNat]? := by
    rw [testedMem, completeClock_frame entry c _ _ away]
    exact congrArg (fun mem => mem[a.toNat]?) unchanged
  have finishResult (s : Machine) (r : Registers)
      (atExit : Cursor place initial 16 r s)
      (exitSP : r .stack = (timespec (sp initial)).base) (exitRA : r .ra = link initial)
      (answer : r .a0 = reference c.reply) (memory : s.mem = tested.mem)
      (body : Replay place c (pc initial) (sp initial) (link initial) tested
        (bodyTrace (pc initial) (sp initial) c) s) :
      ∃ final, VerifiedRun place c initial final := by
    obtain ⟨t, tail, atLink, restored, result, live, frame⟩ := run_return entry c r atExit exitSP exitRA
    refine ⟨t, ⟨⟨?_, atLink⟩, answer ▸ result, restored.trans initialSP.symm, live.1, ?_, ?_⟩⟩
    · simpa only [programTrace, List.append_assoc] using setup.append (body.append tail)
    · exact frame.trans (memory.trans testedMemory)
    · intro a away
      rw [frame, memory]
      exact testedOutside a away
  cases outcome : c.reply with
  | time sample =>
    have yes : Cursor place initial 8 rf' tested := by simpa only [outcome, selectedSlot] using testedAt
    obtain ⟨sec, nsec⟩ := successful_timespec
      (s := put ready .nextPC (straight (pc initial) 4)) entry c sample outcome (sitePC (pc initial) 5)
    have view : stackView place tested =
        stackView place (completeClock place (timespec (sp initial)).base (sitePC (pc initial) 5) c
          (put ready .nextPC (straight (pc initial) 4))) := by unfold stackView; rw [testedMem]
    obtain ⟨out, r, exit, exitSP, exitRA, value, normalMem, body⟩ :=
      run_success entry c sample rf' yes testedZero testedStack testedLink (view ▸ sec) (view ▸ nsec)
    exact finishResult out r exit exitSP exitRA (outcome ▸ value) normalMem
      (by simpa only [bodyTrace, outcome] using body)
  | error errno positive valid =>
    have no : Cursor place initial 16 rf' tested := by simpa only [outcome, selectedSlot] using testedAt
    exact finishResult tested rf' no testedStack testedLink (by simpa [outcome, reference] using testedStatus) rfl
      (by simpa only [bodyTrace, outcome] using Replay.done tested)

end Discv5.ShellNow.LinuxRISCV64
