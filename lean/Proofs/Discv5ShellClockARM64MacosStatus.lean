import Proofs.Discv5ShellClockARM64MacosImport

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem status_branch {clockAPI rngAPI : Address} {s current : State} (entry : Entry clockAPI rngAPI s)
    (reply : RandomCompletion) (image : Loaded words s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC s.pc 13) :
    Replay s.pc (continuation s) rngAPI (destination s) reply current [⟨sitePC s.pc 13, none, none, none⟩]
      (current.setPC (if current.readReg .W32 .x0 = 0#64 then sitePC s.pc 14 else sitePC s.pc 15)) := by
  have step : (program s.pc).evalInst instructions[13]! current =
      current.setPC (if current.readReg .W32 .x0 = 0#64 then sitePC s.pc 14 else sitePC s.pc 15) := by
    change (if ((current.readReg .W32 .x0 == 0#64) != true) then current.setPC (current.pc + 8#64)
      else current.advancePC) = _
    by_cases zero : current.readReg .W32 .x0 = 0#64 <;>
      simp [zero, State.advancePC, State.setPC, pc, sitePC, BitVec.add_assoc]
  have retired := retire reply entry ⟨13, by decide⟩ image running pc step
  change Replay s.pc (continuation s) rngAPI (destination s) reply current [⟨current.pc, none, none, none⟩] _ at retired
  rwa [pc] at retired

def setSuccess (s : State) : State := Discv5.Model.NodeCount.ARM64.writeAt s 20 0 (s.pc + 4#64)

theorem success_step {clockAPI rngAPI : Address} {s current : State} (entry : Entry clockAPI rngAPI s)
    (reply : RandomCompletion) (image : Loaded words s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC s.pc 14) :
    Replay s.pc (continuation s) rngAPI (destination s) reply current [⟨sitePC s.pc 14, none, none, none⟩] (setSuccess current) := by
  have effect : (program s.pc).evalInst instructions[14]! current = setSuccess current := by
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant 20 0) current = _
    rw [Discv5.Model.NodeCount.ARM64.eval_constant _ 20 0 (by decide)]
    rfl
  have retired := retire reply entry ⟨14, by decide⟩ image running pc effect
  change Replay s.pc (continuation s) rngAPI (destination s) reply current [⟨current.pc, none, none, none⟩] _ at retired
  rwa [pc] at retired
end Discv5.ShellClock.ARM64.Macos
