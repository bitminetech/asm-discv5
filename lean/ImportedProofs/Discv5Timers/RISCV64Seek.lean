import ImportedProofs.Discv5Timers.RISCV64Compare
import ImportedProofs.Discv5Timers.RISCV64Loops

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Survey (p : Placement) (s : Machine) (table : Word) (i : Input) : Prop where
  valid : ∀ k < NodeFind.slotCount, entryAt table 448 k ≠ 0
  marker : ∀ k < NodeFind.slotCount, (mappedBytes (view p s) (entryAt table 448 k+104) 1).zeroExtend 64 = (i.peer k).marker.zeroExtend 64
  flag : ∀ k < NodeFind.slotCount, (i.peer k).marker = 1 → (mappedBytes (view p s) (entryAt table 448 k+108) 1).zeroExtend 64 = (i.peer k).pending.zeroExtend 64
  time : ∀ k < NodeFind.slotCount, (i.peer k).marker = 1 → (i.peer k).pending = 0 → mappedBytes (view p s) (entryAt table 448 k+128) 8 = (i.peer k).check
  memberGrant : ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (entryAt table 448 k+104)
  flagGrant : ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (entryAt table 448 k+108)
  checkGrant : ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → WordRead p t (entryAt table 448 k+128)

theorem Survey.previous {p : Placement} {s : Machine} {table : Word} {i : Input} {j k : Nat}
    (g : Survey p s table i) (lt : j < NodeFind.slotCount) (hit : oldest i j = some k) :
    mappedBytes (view p s) (entryAt table 448 k+128) 8 = (i.peer k).check := by
  obtain ⟨small,due,_⟩ := selected_first hit
  exact g.time k (Nat.lt_trans small lt) due.1 due.2.1

def seekTrace (base table : Word) (i : Input) (j : Nat) : List Access :=
  let first := eligibilityTrace base (entryAt table 448 j) (i.peer j)
  if (i.peer j).due i.now then first ++ preferenceTrace base table i j else first

def seekState (base table : Word) (i : Input) (j : Nat) (s : Machine) :=
  let u := eligibilityState base i.now (i.peer j) s
  if (i.peer j).due i.now then preferenceState base table i j u else u

theorem seek_run {p : Placement} {base stop : Word} {s : Machine} {i : Input} {table : Word} {j : Nat}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (g : Survey p s table i) (lt : j < NodeFind.slotCount)
    (ptr : s.regs.get? .x18 = some (entryAt table 448 j))
    (winner : s.regs.get? .x21 = some (bestBefore i table j))
    (clock : s.regs.get? .x20 = some (i.now)) :
    let t := seekState base table i j s
    BodyReplay base stop s (seekTrace base table i j) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base 53) ∧
    Chosen s t (bestBefore i table (j+1)) := by
  obtain ⟨run,k,c,h,arg⟩ := eligible_run (i.peer j) region pc ptr clock (g.marker j lt)
    (g.flag j lt) (g.time j lt) (g.memberGrant j lt) (g.flagGrant j lt) (g.checkGrant j lt)
  dsimp only [seekTrace,seekState]
  by_cases due : (i.peer j).due i.now
  · rw [if_pos due] at c
    rw [if_pos due,if_pos due]
    obtain ⟨more,k',d,f⟩ := prefer_run (fun t a e => region t (k.trans a) (e.trans h.memory)) c
      (h.slotEq.trans ptr) (h.bestEq.trans winner) (arg due) due
      (fun n hn => g.valid n (Nat.lt_trans hn lt))
      (fun n hit => by unfold view; rw [h.memory]; exact g.previous lt hit)
      (fun n hn t a e => g.checkGrant n (Nat.lt_trans hn lt) t (k.trans a) (e.trans h.memory))
    exact ⟨run.append more,k.trans k',d,f.memory.trans h.memory,f.stackEq.trans h.stackEq,
      f.stateEq.trans h.stateEq,f.slotEq.trans h.slotEq,f.countEq.trans h.countEq,
      f.nowEq.trans h.nowEq,f.bestEq,f.scratchEq.trans h.scratchEq⟩
  · rw [if_neg due] at c
    rw [if_neg due,if_neg due,skip_peer table due]
    exact ⟨run,k,c,h.memory,h.stackEq,h.stateEq,h.slotEq,h.countEq,h.nowEq,h.bestEq.trans winner,h.scratchEq⟩

end Discv5.Timers.RISCV64
