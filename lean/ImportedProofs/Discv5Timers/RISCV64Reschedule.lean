import ImportedProofs.Discv5Timers.RISCV64Alarm

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)

theorem stored_kept (p : Placement) (base : Word) (i : SiteIndex) (s : Machine) (addr value : Word) :
    Kept s (storedWord p base i s addr value) := by
  unfold storedWord
  apply kept_put _ _ _ rfl
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  intro r h
  rw [word_regs]
  exact (kept_put (.refl s) .nextPC _ rfl).registers r h

theorem stored_reg (p : Placement) (base : Word) (i : SiteIndex) (s : Machine) (addr value : Word)
    (r : Register) (h : r ≠ .PC) (g : r ≠ .nextPC) :
    (storedWord p base i s addr value).regs.get? r = s.regs.get? r := by
  unfold storedWord
  rw [read_put_other _ _ _ _ h,word_regs,read_put_other _ _ _ _ g]

def pingDeadlineTrace (base state : Word) :=
  plusSecondTrace base ++ saveCheckTrace base state

def pingDeadlineState (p : Placement) (base state now : Word) (s : Machine) :=
  saveCheckState p base state (now+1000) (plusSecondState base now s)

theorem pingDeadline_run {p : Placement} {base stop : Word} {s : Machine} {state now : Word}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 35))
    (ptr : s.regs.get? .x9 = some (state)) (clock : s.regs.get? .x20 = some (now))
    (grant : OrdinaryWordWrite (put (plusSecondState base now s) .nextPC (fallPC base 36))
      (state+160) (p.physical (state+160))) (aligned : (state+160).toNat % 8 = 0) :
    let t := pingDeadlineState p base state now s
    BodyReplay base stop s (pingDeadlineTrace base state) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base 37) ∧
    t.mem = (patchWord s (p.physical (state+160)) (now+1000)).mem ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  obtain ⟨first,h⟩ := plusSecond_run region pc clock
  let u := plusSecondState base now s
  have loc : u.regs.get? .x9 = some state := by
    simp (disch := decide) only [u,plusSecondState,advance_other,ptr]
  have value : u.regs.get? .x5 = some (now + 1000) := by
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have step := saveCheck_run (s := u) (fun t g e => region t (h.trans g) e)
    (read_put _ _ _) loc value grant aligned
  have edge : fallPC base 36 = sitePC base 37 := pc_add _ _ _ _ rfl
  refine ⟨first.append step,h.trans (stored_kept _ _ _ _ _ _),?_,rfl,?_,?_,?_,?_⟩
  · rw [← edge]
    exact read_put _ _ _
  all_goals simp (disch := decide) only [pingDeadlineState,saveCheckState,stored_reg,plusSecondState,advance_other]

def refreshDeadlineTrace (base state : Word) :=
  nextRefreshTrace base ++ writeRefreshTrace base state

def refreshDeadlineState (p : Placement) (base state now : Word) (s : Machine) :=
  writeRefreshState p base state (now+1800000) (nextRefreshState base now s)

theorem refreshDeadline_run {p : Placement} {base stop : Word} {s : Machine} {state now : Word}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 73))
    (ptr : s.regs.get? .x9 = some (state)) (clock : s.regs.get? .x20 = some (now))
    (grant : OrdinaryWordWrite (put (nextRefreshState base now s) .nextPC (fallPC base 76))
      (state+168) (p.physical (state+168))) (aligned : (state+168).toNat % 8 = 0) :
    let t := refreshDeadlineState p base state now s
    BodyReplay base stop s (refreshDeadlineTrace base state) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base 77) ∧
    t.mem = (patchWord s (p.physical (state+168)) (now+1800000)).mem ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  obtain ⟨first,h⟩ := nextRefresh_run region pc clock
  let u := nextRefreshState base now s
  have loc : u.regs.get? .x9 = some state := by
    simp (disch := decide) only [u,nextRefreshState,advance_other,ptr]
  have value : u.regs.get? .x5 = some (now + 1800000) := by
    rw [BitVec.add_comm now]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have step := writeRefresh_run (s := u) (fun t g e => region t (h.trans g) e)
    (read_put _ _ _) loc value grant aligned
  have edge : fallPC base 76 = sitePC base 77 := pc_add _ _ _ _ rfl
  refine ⟨first.append step,h.trans (stored_kept _ _ _ _ _ _),?_,rfl,?_,?_,?_,?_⟩
  · rw [← edge]
    exact read_put _ _ _
  all_goals simp (disch := decide) only [refreshDeadlineState,writeRefreshState,stored_reg,nextRefreshState,advance_other]

end Discv5.Timers.RISCV64
