import ImportedProofs.Discv5Timers.X86_64Survey

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def alarmTrace (base state : Word) : List Access :=
  checkLaterTrace base state

def alarmState (base : Word) (i : Input) (s : Cpu) :=
  checkLaterState base i.now i.nextPing s

theorem alarm_run {initial s : Cpu} {state : Word} (i : Input)
    (entry : SaveEntry initial) (cur : Cursor initial 25 s)
    (valid : canonical (sitePC initial.rip 60) = true)
    (ptr : s.regs.rbx = state) (clock : s.regs.r13 = i.now)
    (read : s.mem.readSize .q (state+160) = i.nextPing) :
    let t := alarmState initial.rip i s
    Replay initial.rip (continuation initial) s (alarmTrace initial.rip state) t ∧
    Cursor initial (if pingDue i then 27 else 60) t ∧ Held s t := by
  obtain ⟨run,c⟩ := checkLater_run entry cur clock ptr read valid
  rw [ping_case] at c
  exact ⟨run,c,by constructor <;> rfl⟩

def refreshGateTrace (base state : Word) (i : Input) : List Access :=
  let first := refreshTimeTrace base (state+168) ++ disabledTrace base
  if i.nextRefresh = 0 then first else first ++ waitingTrace base

def refreshGateState (base : Word) (i : Input) (s : Cpu) :=
  let t := disabledState base i.nextRefresh (refreshTimeState base i.nextRefresh s)
  if i.nextRefresh = 0 then t else waitingState base i.now i.nextRefresh t

theorem refreshGate_run {initial s : Cpu} {state : Word} (i : Input)
    (entry : SaveEntry initial) (cur : Cursor initial 60 s)
    (valid : canonical (sitePC initial.rip 71) = true)
    (ptr : s.regs.rbx = state) (clock : s.regs.r13 = i.now)
    (read : s.mem.readSize .q (state+168) = i.nextRefresh) :
    let t := refreshGateState initial.rip i s
    Replay initial.rip (continuation initial) s (refreshGateTrace initial.rip state i) t ∧
    Cursor initial (if refreshDue i then 65 else 71) t ∧ Held s t := by
  obtain ⟨m,c⟩ := refreshTime_run entry cur (congrArg (· + 168#64) ptr) read
  obtain ⟨b,d⟩ := disabled_run (answer := i.nextRefresh) entry c rfl valid
  rw [disabled_case] at d
  dsimp only [refreshGateTrace,refreshGateState]
  by_cases disabled : i.nextRefresh = 0
  · have off : ¬ refreshDue i := fun h => h.1 disabled
    rw [if_pos disabled] at d
    rw [if_pos disabled,if_pos disabled,if_neg off]
    exact ⟨m.append b,d,by constructor <;> rfl⟩
  rw [if_neg disabled] at d
  rw [if_neg disabled,if_neg disabled,← refresh_case i disabled]
  obtain ⟨v,h⟩ := waiting_run (endAt := i.nextRefresh) entry d clock rfl valid
  exact ⟨(m.append b).append v,h,by constructor <;> rfl⟩

theorem winner_run {initial s : Cpu} {table : Word} {i : Input}
    (entry : SaveEntry initial) (cur : Cursor initial 47 s)
    (valid : canonical (sitePC initial.rip 60) = true)
    (winner : s.regs.r14 = bestBefore i table NodeFind.slotCount)
    (validTable : ∀ k < NodeFind.slotCount, entryAt table 448 k ≠ 0) :
    let t := noPeerState initial.rip (bestBefore i table NodeFind.slotCount) s
    Replay initial.rip (continuation initial) s (noPeerTrace initial.rip) t ∧
    Cursor initial (if oldest i NodeFind.slotCount = none then 60 else 49) t ∧ Held s t := by
  obtain ⟨run,h⟩ := noPeer_run entry cur winner valid
  have dest : noPeerTarget (bestBefore i table NodeFind.slotCount) =
      if oldest i NodeFind.slotCount = none then 60 else 49 := by
    simp only [absent_case,no_previous validTable]
  rw [← dest]
  exact ⟨run,h,by constructor <;> rfl⟩

end Discv5.Timers.X86_64
