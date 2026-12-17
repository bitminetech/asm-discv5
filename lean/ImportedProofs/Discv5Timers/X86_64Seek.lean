import ImportedProofs.Discv5Timers.X86_64Compare
import ImportedProofs.Discv5Timers.X86_64Loops

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Survey (s : Cpu) (table : Word) (i : Input) : Prop where
  valid : ∀ k < NodeFind.slotCount, entryAt table 448 k ≠ 0
  marker : ∀ k < NodeFind.slotCount, s.mem.read (entryAt table 448 k+104) = (i.peer k).marker
  flag : ∀ k < NodeFind.slotCount, (i.peer k).marker = 1 → s.mem.read (entryAt table 448 k+108) = (i.peer k).pending
  time : ∀ k < NodeFind.slotCount, (i.peer k).marker = 1 → (i.peer k).pending = 0 → s.mem.readSize .q (entryAt table 448 k+128) = (i.peer k).check

theorem Survey.previous {s : Cpu} {table : Word} {i : Input} {j k : Nat}
    (g : Survey s table i) (lt : j < NodeFind.slotCount) (hit : oldest i j = some k) :
    s.mem.readSize .q (entryAt table 448 k+128) = (i.peer k).check := by
  obtain ⟨small,due,_⟩ := selected_first hit
  exact g.time k (Nat.lt_trans small lt) due.1 due.2.1

def seekTrace (base table : Word) (i : Input) (j : Nat) : List Access :=
  let first := eligibilityTrace base (entryAt table 448 j) (i.peer j)
  if (i.peer j).due i.now then first ++ preferenceTrace base table i j else first

def seekState (base table : Word) (i : Input) (j : Nat) (s : Cpu) :=
  let u := eligibilityState base i.now (i.peer j) s
  if (i.peer j).due i.now then preferenceState base table i j u else u

theorem seek_run {initial s : Cpu} {i : Input} {table : Word} {j : Nat}
    (entry : SaveEntry initial) (cur : Cursor initial 32 s)
    (take : canonical (sitePC initial.rip 43) = true) (done : canonical (sitePC initial.rip 44) = true)
    (g : Survey s table i) (lt : j < NodeFind.slotCount)
    (ptr : s.regs.rbp = entryAt table 448 j)
    (winner : s.regs.r14 = bestBefore i table j)
    (clock : s.regs.r13 = i.now) :
    let t := seekState initial.rip table i j s
    Replay initial.rip (continuation initial) s (seekTrace initial.rip table i j) t ∧
    Cursor initial 44 t ∧
    Chosen s t (bestBefore i table (j+1)) := by
  obtain ⟨run,c,h,arg⟩ := eligible_run (i.peer j) entry cur ptr clock (g.marker j lt)
    (g.flag j lt) (g.time j lt) done
  dsimp only [seekTrace,seekState]
  by_cases due : (i.peer j).due i.now
  · rw [if_pos due] at c
    rw [if_pos due,if_pos due]
    obtain ⟨more,d,f⟩ := prefer_run entry c
      (h.slotEq.trans ptr) (h.bestEq.trans winner) (arg due) due
      (fun n hn => g.valid n (Nat.lt_trans hn lt))
      (fun n hit => by rw [h.memory]; exact g.previous lt hit)
      take done
    exact ⟨run.append more,d,f.memory.trans h.memory,f.stackEq.trans h.stackEq,
      f.stateEq.trans h.stateEq,f.slotEq.trans h.slotEq,f.countEq.trans h.countEq,
      f.nowEq.trans h.nowEq,f.bestEq,f.scratchEq.trans h.scratchEq⟩
  · rw [if_neg due] at c
    rw [if_neg due,if_neg due,skip_peer table due]
    exact ⟨run,c,h.memory,h.stackEq,h.stateEq,h.slotEq,h.countEq,h.nowEq,h.bestEq.trans winner,h.scratchEq⟩

end Discv5.Timers.X86_64
