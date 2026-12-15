import Proofs.Discv5ShellReceiveMacOSArm64ClockEntry

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def saveSample (s : State) := (s.writeReg64 (.gpr 22) (s.readReg64 .x0)).advancePC

def loadDeadline (s : State) :=
  ((saveSample s).writeReg64 (.gpr 23) (s.mem.read64 (s.readReg64 (.gpr 20)))).advancePC

def timebaseArgs (s : State) :=
  ((loadDeadline s).writeReg64 .x0 (s.sp + 216)).advancePC

def timebaseArgState (s : State) : Nat → State
  | 0 => s
  | 1 => saveSample s
  | 2 => loadDeadline s
  | _ => timebaseArgs s

def timebaseArgIns (i : Fin 3) : Instr :=
  match i.val with
  | 0 => .logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0
  | 1 => .ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 20) 0)
  | _ => .addSubImm .W64 .ADD .x0 .sp 216 false

theorem timebase_args {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 9) (read : s.mem.canRead (s.readReg64 (.gpr 20)) 8 = true)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop) :
    let u := timebaseArgs s
    ∃ trace, trace.length = 3 ∧ Segment base stop s trace u ∧
      u.pc = sitePC base 12 ∧ u.status = .Running ∧
      u.readReg64 .x0 = s.sp + 216 ∧ u.readReg64 (.gpr 22) = s.readReg64 .x0 ∧
      u.readReg64 (.gpr 23) = s.mem.read64 (s.readReg64 (.gpr 20)) ∧
      u.sp = s.sp ∧ u.mem = s.mem := by
  have load : (linkedProgram base).evalInst (timebaseArgIns ⟨1, by decide⟩) (saveSample s) =
      loadDeadline s := by
    change (if !(s.mem.canRead (s.readReg64 (.gpr 20) + 0#64) 8) then _ else _) = _
    rw [BitVec.add_zero, read]
    change ((saveSample s).writeReg64 (.gpr 23)
      (s.mem.read64 (s.readReg64 (.gpr 20) + 0#64))).advancePC = _
    rw [BitVec.add_zero]
    rfl
  have three (n : Nat) (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have block : Block base 9 3 (timebaseArgState s) timebaseArgIns := by
    refine ⟨by rw [Linked.length]; decide, pc, live, ?_, ?_, ?_, ?_⟩
    · rintro ⟨n,h⟩
      rcases three n h with rfl | rfl | rfl <;> exact image
    · decide +kernel
    · rintro ⟨n,h⟩
      rcases three n h with rfl | rfl | rfl
      · exact Discv5.Action.ARM64.move_gpr base s (.gpr 22) .x0
      · exact load
      · exact addImmediate base (loadDeadline s) .x0 .sp 216
    · rintro ⟨n,h⟩
      rcases three n h with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  obtain ⟨tr,len,run,next,active⟩ := block.run outside 3 (by decide)
  exact ⟨tr,len,run,next,active,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.ShellReceive.MacOS.ARM64
