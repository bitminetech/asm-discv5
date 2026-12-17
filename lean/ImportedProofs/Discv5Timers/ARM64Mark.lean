import Proofs.Discv5NodeRemoveARM64Memory
import ImportedProofs.Discv5Timers.ARM64Reschedule

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

theorem allocated_run {initial s : State} {answer : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 61 s)
    (status : s.readReg64 (.gpr 0) = answer) :
    let t := request_startResultState initial.pc answer s
    Replay initial.pc (continuation initial) s (request_startResultTrace initial.pc) t ∧
    Cursor initial (if answer = 0 then 67 else 62) t ∧ Held s t := by
  obtain ⟨r,h⟩ := request_startResult_run entry cur status
  rw [← allocation_case]
  exact ⟨r,h,by constructor <;> rfl⟩

def markFlag (base node : Word) (s : State) :=
  setPendingState base (node+108) 1 (busyState base s)

def markTrace (base node : Word) :=
  (busyTrace base ++ setPendingTrace base (node+108)) ++
    (addDelayArmTrace base ++ retryTrace base (node+128))

def markState (base node now : Word) (s : State) :=
  retryState base (node+128) (now+30000)
    (addDelayArmState base (markFlag base node s))

theorem mark_run {initial s : State} {node now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 62 s)
    (ptr : s.readReg64 (.gpr 23) = node) (clock : s.readReg64 (.gpr 22) = now)
    (set : s.mem.canWrite (node+108) 1 = true)
    (grant : s.mem.canWrite (node+128) 8 = true)
    (sep : ¬ (callerCode initial).Contains (node+108))
    (apart : ∀ z < 8, ¬ (callerCode initial).Contains (node+128 + BitVec.ofNat 64 z)) :
    let t := markState initial.pc node now s
    Replay initial.pc (continuation initial) s (markTrace initial.pc node) t ∧
    Cursor initial 67 t ∧
    t.mem = (s.mem.write8 (node+108) 1).write64 (node+128) (now+30000) ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  obtain ⟨r0,c⟩ := busy_run entry cur
  obtain ⟨r1,d⟩ := setPending_run (val := 1) entry c (congrArg (· + 108#64) ptr) rfl set sep
  obtain ⟨r2,e⟩ := addDelayArm_run entry d
  obtain ⟨r3,f⟩ := retry_run entry e (congrArg (· + 128#64) ptr) (congrArg (· + 30000#64) clock)
    ((Discv5.Model.NodeRemove.ARM64.write8_canWrite s.mem (node+108) (node+128) 1 8).trans grant) apart
  exact ⟨(r0.append r1).append (r2.append r3),f,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.Timers.ARM64
