import ImportedProofs.Discv5Timers.ARM64Survey

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def alarmTrace (base state : Word) : List Access :=
  checkTimeTrace base (state+160) ++ checkLaterTrace base

def alarmState (base : Word) (i : Input) (s : State) :=
  checkLaterState base i.nextPing i.now (checkTimeState base i.nextPing s)

theorem alarm_run {initial s : State} {state : Word} (i : Input)
    (entry : SaveEntry initial) (cur : Cursor initial 30 s)
    (ptr : s.readReg64 (.gpr 19) = state) (clock : s.readReg64 (.gpr 22) = i.now)
    (read : s.mem.read64 (state+160) = i.nextPing) (grant : s.mem.canRead (state+160) 8 = true) :
    let t := alarmState initial.pc i s
    Replay initial.pc (continuation initial) s (alarmTrace initial.pc state) t ∧
    Cursor initial (if pingDue i then 33 else 67) t ∧ Held s t := by
  obtain ⟨r,c⟩ := checkTime_run entry cur (congrArg (· + 160#64) ptr) read grant
  obtain ⟨more,d⟩ := checkLater_run (pos := i.nextPing) entry c rfl clock
  rw [ping_case] at d
  exact ⟨r.append more,d,by constructor <;> rfl⟩

def refreshGateTrace (base state : Word) (i : Input) : List Access :=
  let first := refreshTimeTrace base (state+168) ++ disabledTrace base
  if i.nextRefresh = 0 then first else first ++ waitingTrace base

def refreshGateState (base : Word) (i : Input) (s : State) :=
  let t := disabledState base i.nextRefresh (refreshTimeState base i.nextRefresh s)
  if i.nextRefresh = 0 then t else waitingState base i.nextRefresh i.now t

theorem refreshGate_run {initial s : State} {state : Word} (i : Input)
    (entry : SaveEntry initial) (cur : Cursor initial 67 s)
    (ptr : s.readReg64 (.gpr 19) = state) (clock : s.readReg64 (.gpr 22) = i.now)
    (read : s.mem.read64 (state+168) = i.nextRefresh) (grant : s.mem.canRead (state+168) 8 = true) :
    let t := refreshGateState initial.pc i s
    Replay initial.pc (continuation initial) s (refreshGateTrace initial.pc state i) t ∧
    Cursor initial (if refreshDue i then 71 else 80) t ∧ Held s t := by
  obtain ⟨m,c⟩ := refreshTime_run entry cur (congrArg (· + 168#64) ptr) read grant
  obtain ⟨b,d⟩ := disabled_run (answer := i.nextRefresh) entry c rfl
  rw [disabled_case] at d
  dsimp only [refreshGateTrace,refreshGateState]
  by_cases disabled : i.nextRefresh = 0
  · have off : ¬ refreshDue i := fun h => h.1 disabled
    rw [if_pos disabled] at d
    rw [if_pos disabled,if_pos disabled,if_neg off]
    exact ⟨m.append b,d,by constructor <;> rfl⟩
  rw [if_neg disabled] at d
  rw [if_neg disabled,if_neg disabled,← refresh_case i disabled]
  obtain ⟨v,h⟩ := waiting_run (pos := i.nextRefresh) entry d rfl clock
  exact ⟨(m.append b).append v,h,by constructor <;> rfl⟩

theorem winner_run {initial s : State} {table : Word} {i : Input}
    (entry : SaveEntry initial) (cur : Cursor initial 54 s)
    (winner : s.readReg64 (.gpr 23) = bestBefore i table NodeFind.slotCount)
    (validTable : ∀ k < NodeFind.slotCount, entryAt table 448 k ≠ 0) :
    let t := noPeerState initial.pc (bestBefore i table NodeFind.slotCount) s
    Replay initial.pc (continuation initial) s (noPeerTrace initial.pc) t ∧
    Cursor initial (if oldest i NodeFind.slotCount = none then 67 else 55) t ∧ Held s t := by
  obtain ⟨run,h⟩ := noPeer_run entry cur winner
  have dest : noPeerTarget (bestBefore i table NodeFind.slotCount) =
      if oldest i NodeFind.slotCount = none then 67 else 55 := by
    simp only [absent_case,no_previous validTable]
  rw [← dest]
  exact ⟨run,h,by constructor <;> rfl⟩

end Discv5.Timers.ARM64
