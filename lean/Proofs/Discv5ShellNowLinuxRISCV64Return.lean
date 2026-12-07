import Proofs.Discv5ShellNowLinuxRISCV64Prologue

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def returnTrace (base : Address) : List Observation :=
  [plainObservation base 16, plainObservation base 17]

theorem run_return {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (rf : Registers) (live : Cursor place initial 16 rf s)
    (stack : rf .stack = (timespec (sp initial)).base) (saved : rf .ra = link initial) :
    ∃ t, Replay place c (pc initial) (sp initial) (link initial) s (returnTrace (pc initial)) t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x2 = some (sp initial) ∧
      t.regs.get? .x10 = some (rf .a0) ∧ Stable place (pc initial) initial t ∧ t.mem = s.mem := by
  have epilogue := step_register (c := c) entry 16 17 rf live (by decide) (straight_to _ _ _ rfl)
    .stack (rf .stack + 16#64) (by decide)
    (run_add _ _ (putNext_agrees live.known _) .stack .stack 16)
  obtain ⟨atRet, mem, epilogueRun⟩ := epilogue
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
  have rsp : out.regs.get? .x2 = some (sp initial) := by
    have h := updated .stack
    change out.regs.get? .x2 = _ at h
    simpa [setReg, stack, timespec, BitVec.sub_add_cancel] using h
  have rvalue : out.regs.get? .x10 = some (rf .a0) := by
    have h := updated .a0
    simpa [setReg, GPR.read] using h
  exact ⟨out, epilogueRun.append returned, read_put _ _ _, rsp, rvalue,
    (stageStable.trans (put_stable ready .nextPC (link initial) rfl)).trans (put_stable jumped .PC (link initial) rfl), mem⟩

end Discv5.ShellNow.LinuxRISCV64
