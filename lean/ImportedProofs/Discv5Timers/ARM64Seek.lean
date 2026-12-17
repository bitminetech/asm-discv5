import ImportedProofs.Discv5Timers.ARM64Compare
import ImportedProofs.Discv5Timers.ARM64Loops

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Survey (s : State) (table : Word) (i : Input) : Prop where
  valid : ∀ k < NodeFind.slotCount, entryAt table 448 k ≠ 0
  marker : ∀ k < NodeFind.slotCount, s.mem.read8 (entryAt table 448 k+104) = (i.peer k).marker
  flag : ∀ k < NodeFind.slotCount, (i.peer k).marker = 1 → s.mem.read8 (entryAt table 448 k+108) = (i.peer k).pending
  time : ∀ k < NodeFind.slotCount, (i.peer k).marker = 1 → (i.peer k).pending = 0 → s.mem.read64 (entryAt table 448 k+128) = (i.peer k).check
  memberGrant : ∀ k < NodeFind.slotCount, s.mem.canRead (entryAt table 448 k+104) 1 = true
  flagGrant : ∀ k < NodeFind.slotCount, s.mem.canRead (entryAt table 448 k+108) 1 = true
  checkGrant : ∀ k < NodeFind.slotCount, s.mem.canRead (entryAt table 448 k+128) 8 = true

theorem Survey.previous {s : State} {table : Word} {i : Input} {j k : Nat}
    (g : Survey s table i) (lt : j < NodeFind.slotCount) (hit : oldest i j = some k) :
    s.mem.read64 (entryAt table 448 k+128) = (i.peer k).check := by
  obtain ⟨small,due,_⟩ := selected_first hit
  exact g.time k (Nat.lt_trans small lt) due.1 due.2.1

def seekTrace (base table : Word) (i : Input) (j : Nat) : List Access :=
  let first := eligibilityTrace base (entryAt table 448 j) (i.peer j)
  if (i.peer j).due i.now then first ++ preferenceTrace base table i j else first

def seekState (base table : Word) (i : Input) (j : Nat) (s : State) :=
  let u := eligibilityState base i.now (i.peer j) s
  if (i.peer j).due i.now then preferenceState base table i j u else u

theorem seek_run {initial s : State} {i : Input} {table : Word} {j : Nat}
    (entry : SaveEntry initial) (cur : Cursor initial 38 s)
    (g : Survey s table i) (lt : j < NodeFind.slotCount)
    (ptr : s.readReg64 (.gpr 20) = entryAt table 448 j)
    (winner : s.readReg64 (.gpr 23) = bestBefore i table j)
    (clock : s.readReg64 (.gpr 22) = i.now) :
    let t := seekState initial.pc table i j s
    Replay initial.pc (continuation initial) s (seekTrace initial.pc table i j) t ∧
    Cursor initial 51 t ∧
    Chosen s t (bestBefore i table (j+1)) := by
  obtain ⟨run,c,h,arg⟩ := eligible_run (i.peer j) entry cur ptr clock (g.marker j lt)
    (g.flag j lt) (g.time j lt) (g.memberGrant j lt) (g.flagGrant j lt) (g.checkGrant j lt)
  dsimp only [seekTrace,seekState]
  by_cases due : (i.peer j).due i.now
  · rw [if_pos due] at c
    rw [if_pos due,if_pos due]
    obtain ⟨more,d,f⟩ := prefer_run entry c
      (h.slotEq.trans ptr) (h.bestEq.trans winner) (arg due) due
      (fun n hn => g.valid n (Nat.lt_trans hn lt))
      (fun n hit => by rw [h.memory]; exact g.previous lt hit)
      (fun n hn => by rw [h.memory]; exact g.checkGrant n (Nat.lt_trans hn lt))
    exact ⟨run.append more,d,f.memory.trans h.memory,f.stackEq.trans h.stackEq,
      f.stateEq.trans h.stateEq,f.slotEq.trans h.slotEq,f.countEq.trans h.countEq,
      f.nowEq.trans h.nowEq,f.bestEq,f.scratchEq.trans h.scratchEq⟩
  · rw [if_neg due] at c
    rw [if_neg due,if_neg due,skip_peer table due]
    exact ⟨run,c,h.memory,h.stackEq,h.stateEq,h.slotEq,h.countEq,h.nowEq,h.bestEq.trans winner,h.scratchEq⟩

end Discv5.Timers.ARM64
