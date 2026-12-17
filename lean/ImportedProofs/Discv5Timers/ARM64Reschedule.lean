import ImportedProofs.Discv5Timers.ARM64Alarm

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def pingDeadlineTrace (base state : Word) :=
  plusSecondTrace base ++ saveCheckTrace base (state+160)

def pingDeadlineState (base state now : Word) (s : State) :=
  saveCheckState base (state+160) (now+1000) (plusSecondState base s)

theorem pingDeadline_run {initial s : State} {state now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 33 s)
    (ptr : s.readReg64 (.gpr 19) = state) (clock : s.readReg64 (.gpr 22) = now)
    (grant : s.mem.canWrite (state+160) 8 = true)
    (apart : ∀ z < 8, ¬(callerCode initial).Contains (state+160 + BitVec.ofNat 64 z)) :
    let t := pingDeadlineState initial.pc state now s
    Replay initial.pc (continuation initial) s (pingDeadlineTrace initial.pc state) t ∧
    Cursor initial 35 t ∧
    t.mem = s.mem.write64 (state+160) (now+1000) ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  obtain ⟨r,c⟩ := plusSecond_run entry cur
  have value : (plusSecondState initial.pc s).readReg64 (.gpr 9) = now + 1000 := by
    exact congrArg (· + 1000#64) clock
  obtain ⟨w,d⟩ := saveCheck_run entry c (congrArg (· + 160#64) ptr) value grant apart
  exact ⟨r.append w,d,rfl,rfl,rfl,rfl,rfl⟩

def refreshDeadlineTrace (base state : Word) :=
  nextRefreshTrace base ++ writeRefreshTrace base (state+168)

def refreshDeadlineState (base state now : Word) (s : State) :=
  writeRefreshState base (state+168) (now+1800000) (nextRefreshState base s)

theorem refreshDeadline_run {initial s : State} {state now : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 71 s)
    (ptr : s.readReg64 (.gpr 19) = state) (clock : s.readReg64 (.gpr 22) = now)
    (grant : s.mem.canWrite (state+168) 8 = true)
    (apart : ∀ z < 8, ¬(callerCode initial).Contains (state+168 + BitVec.ofNat 64 z)) :
    let t := refreshDeadlineState initial.pc state now s
    Replay initial.pc (continuation initial) s (refreshDeadlineTrace initial.pc state) t ∧
    Cursor initial 77 t ∧
    t.mem = s.mem.write64 (state+168) (now+1800000) ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  obtain ⟨r,c⟩ := nextRefresh_run entry cur
  have value : (nextRefreshState initial.pc s).readReg64 (.gpr 9) = now + 1800000 := by
    exact congrArg (· + 1800000#64) clock
  obtain ⟨w,d⟩ := writeRefresh_run entry c (congrArg (· + 168#64) ptr) value grant apart
  exact ⟨r.append w,d,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.Timers.ARM64
