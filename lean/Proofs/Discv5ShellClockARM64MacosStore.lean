import Proofs.Discv5ShellClockARM64MacosCall
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem clock_branch {clockAPI rngAPI : Address} {s current : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion)
    (image : Loaded words s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC s.pc 8) :
    Replay s.pc (continuation s) rngAPI (destination s) reply current [⟨sitePC s.pc 8, none, none, none⟩]
      (current.setPC (if current.readReg64 .x0 = 0#64 then sitePC s.pc 15 else sitePC s.pc 9)) := by
  have step : (program s.pc).evalInst instructions[8]! current =
      current.setPC (if current.readReg64 .x0 = 0#64 then sitePC s.pc 15 else sitePC s.pc 9) := by
    change (if (current.readReg64 .x0 == 0#64) then current.setPC (current.pc + 28#64)
      else current.advancePC) = _
    by_cases zero : current.readReg64 .x0 = 0#64 <;>
      simp [zero, State.advancePC, State.setPC, pc, sitePC, BitVec.add_assoc]
  have retired := retire reply entry ⟨8, by decide⟩ image running pc step
  change Replay s.pc (continuation s) rngAPI (destination s) reply current [⟨current.pc, none, none, none⟩] _ at retired
  rwa [pc] at retired

def timestampStored (current : State) : State :=
  (current.setMem (current.mem.write64 (current.readReg64 (.gpr 19)) (current.readReg64 .x0))).advancePC

theorem store_timestamp {clockAPI rngAPI : Address} {s current : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion)
    (image : Loaded words s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC s.pc 9) (pointer : current.readReg64 (.gpr 19) = destination s)
    (grant : current.mem.canWrite (destination s) 8 = true) :
    Replay s.pc (continuation s) rngAPI (destination s) reply current
      [⟨sitePC s.pc 9, none, some (destination s, 8), none⟩] (timestampStored current) := by
  have step : (program s.pc).evalInst instructions[9]! current = timestampStored current := by
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.str .X64 .x0 (.Offset (.gpr 19) 0)) current = _
    have permitted : current.mem.canWrite (current.readReg64 (.gpr 19) + 0#64) 8 = true := by
      rw [BitVec.add_zero, pointer]
      exact grant
    have stored := Discv5.Action.ARM64.store_gpr s.pc current 0 19 0#64 permitted
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.str .X64 .x0 (.Offset (.gpr 19) 0#64)) current = _ at stored
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.str .X64 .x0 (.Offset (.gpr 19) 0#64)) current = _
    rw [stored, BitVec.add_zero]
    rfl
  have retired := retire reply entry ⟨9, by decide⟩ image running pc step
  change Replay s.pc (continuation s) rngAPI (destination s) reply current
    [⟨current.pc, none, some (current.readReg64 (.gpr 19) + 0#64, 8), none⟩] _ at retired
  simpa only [pc, pointer, BitVec.add_zero] using retired

theorem image_after_tick_store {clockAPI rngAPI : Address} {s current : State} (entry : Entry clockAPI rngAPI s)
    (same : ∀ a, (code s).Contains a → current.mem.cells a = s.mem.cells a)
    (pointer : current.readReg64 (.gpr 19) = destination s) :
    Loaded words s.pc (timestampStored current).mem := by
  apply image_from_code_cells entry
  intro a inCode
  have apart : ¬ Discv5.ShellSockaddr.ARM64.Within (destination s) 8 a := by
    rintro ⟨i, hi, eq⟩
    have inTick : (tick s).Contains a := by
      rw [eq]
      apply Discv5.Bucket.ARM64.offset_in entry.tickValid
      change i < 40
      omega
    exact (entry.stable (tick s) (by simp)).1 a inCode inTick
  change (current.mem.write64 (current.readReg64 (.gpr 19)) (current.readReg64 .x0)).cells a = _
  rw [pointer, Discv5.Bucket.ARM64.write64_outside _ _ _ _ apart]
  exact same a inCode

end Discv5.ShellClock.ARM64.Macos
