import ImportedProofs.Discv5Timers.RISCV64Survey

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def alarmTrace (base state : Word) : List Access :=
  checkTimeTrace base state ++ checkLaterTrace base

def alarmState (base : Word) (i : Input) (s : Machine) :=
  checkLaterState base i.now i.nextPing (checkTimeState base i.nextPing s)

theorem alarm_run {p : Placement} {base stop : Word} {s : Machine} {state : Word} (i : Input)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (ptr : s.regs.get? .x9 = some (state)) (clock : s.regs.get? .x20 = some (i.now))
    (read : mappedBytes (view p s) (state+160) 8 = i.nextPing)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (state+160)) :
    let t := alarmState base i s
    BodyReplay base stop s (alarmTrace base state) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base (if pingDue i then 35 else 70)) ∧ Held s t := by
  obtain ⟨m,k⟩ := checkTime_run region pc ptr grant read
  have stamp : (checkTimeState base i.nextPing s).regs.get? .x20 = some i.now :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans clock
  obtain ⟨b,l⟩ := checkLater_run (endAt := i.nextPing) (fun t h e => region t (k.trans h) e)
    (read_put _ _ _) stamp ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  rw [← ping_case]
  refine ⟨m.append b,k.trans l,read_put _ _ _,?_⟩
  constructor
  · rfl
  all_goals simp (disch := decide) only [alarmState,checkLaterState,checkTimeState,branch_reg,advance_other]

def refreshGateTrace (base state : Word) (i : Input) : List Access :=
  let first := refreshTimeTrace base state ++ disabledTrace base
  if i.nextRefresh = 0 then first else first ++ waitingTrace base

def refreshGateState (base : Word) (i : Input) (s : Machine) :=
  let t := disabledState base i.nextRefresh (refreshTimeState base i.nextRefresh s)
  if i.nextRefresh = 0 then t else waitingState base i.now i.nextRefresh t

theorem refreshGate_run {p : Placement} {base stop : Word} {s : Machine} {state : Word} (i : Input)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 70))
    (ptr : s.regs.get? .x9 = some (state)) (clock : s.regs.get? .x20 = some (i.now))
    (read : mappedBytes (view p s) (state+168) 8 = i.nextRefresh)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (state+168)) :
    let t := refreshGateState base i s
    BodyReplay base stop s (refreshGateTrace base state i) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base (if refreshDue i then 73 else 80)) ∧ Held s t := by
  obtain ⟨m,k⟩ := refreshTime_run region pc ptr grant read
  obtain ⟨b,l⟩ := disabled_run (answer := i.nextRefresh) (fun t h e => region t (k.trans h) e)
    (read_put _ _ _) ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  let u := disabledState base i.nextRefresh (refreshTimeState base i.nextRefresh s)
  have d : u.regs.get? .PC = some (sitePC base (disabledTarget i.nextRefresh)) := read_put _ _ _
  have ku := k.trans l
  rw [disabled_case] at d
  dsimp only [refreshGateTrace,refreshGateState]
  by_cases disabled : i.nextRefresh = 0
  · have off : ¬ refreshDue i := fun h => h.1 disabled
    rw [if_pos disabled] at d
    rw [if_pos disabled,if_pos disabled,if_neg off]
    refine ⟨m.append b,ku,d,?_⟩
    constructor
    · rfl
    all_goals simp (disch := decide) only [disabledState,refreshTimeState,branch_reg,advance_other]
  rw [if_neg disabled] at d
  rw [if_neg disabled,if_neg disabled,← refresh_case i disabled]
  have stamp : u.regs.get? .x20 = some i.now := by
    simp (disch := decide) only [u,disabledState,refreshTimeState,branch_reg,advance_other,clock]
  have deadline : u.regs.get? .x5 = some i.nextRefresh := by
    dsimp only [u,disabledState]
    rw [branch_reg _ _ _ (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨v,h⟩ := waiting_run (s := u) (fun t g e => region t (ku.trans g) e) d stamp deadline
  refine ⟨(m.append b).append v,ku.trans h,read_put _ _ _,?_⟩
  constructor
  · rfl
  all_goals simp (disch := decide) only [waitingState,disabledState,refreshTimeState,branch_reg,advance_other]

theorem winner_run {p : Placement} {base stop : Word} {s : Machine} {table : Word} {i : Input}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 56))
    (winner : s.regs.get? .x21 = some (bestBefore i table NodeFind.slotCount))
    (validTable : ∀ k < NodeFind.slotCount, entryAt table 448 k ≠ 0) :
    let t := noPeerState base (bestBefore i table NodeFind.slotCount) s
    BodyReplay base stop s (noPeerTrace base) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base (if oldest i NodeFind.slotCount = none then 70 else 57)) ∧ Held s t := by
  obtain ⟨run,h⟩ := noPeer_run region pc winner
  have dest : noPeerTarget (bestBefore i table NodeFind.slotCount) =
      if oldest i NodeFind.slotCount = none then 70 else 57 := by
    simp only [absent_case,no_previous validTable]
  rw [← dest]
  refine ⟨run,h,read_put _ _ _,?_⟩
  constructor
  · rfl
  all_goals simp (disch := decide) only [noPeerState,branch_reg]

end Discv5.Timers.RISCV64
