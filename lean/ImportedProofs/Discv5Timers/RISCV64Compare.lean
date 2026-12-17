import ImportedProofs.Discv5Timers.RISCV64Eligible
import ImportedProofs.Discv5Timers.Choice

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Chosen (s t : Machine) (next : Word) : Prop where
  memory : t.mem = s.mem
  stackEq : t.regs.get? .x2 = s.regs.get? .x2
  stateEq : t.regs.get? .x9 = s.regs.get? .x9
  slotEq : t.regs.get? .x18 = s.regs.get? .x18
  countEq : t.regs.get? .x19 = s.regs.get? .x19
  nowEq : t.regs.get? .x20 = s.regs.get? .x20
  bestEq : t.regs.get? .x21 = some next
  scratchEq : t.regs.get? .x26 = s.regs.get? .x26

def preferenceTrace (base table : Word) (i : Input) (j : Nat) : List Access :=
  match oldest i j with
  | none => firstChoiceTrace base ++ rememberTrace base
  | some k =>
    let head := firstChoiceTrace base ++ (previousTrace base (entryAt table 448 k) ++ noEarlierTrace base)
    if earlier i j k then head ++ rememberTrace base else head

def preferenceState (base table : Word) (i : Input) (j : Nat) (s : Machine) :=
  match oldest i j with
  | none => rememberState base (entryAt table 448 j) (firstChoiceState base 0 s)
  | some k =>
    let t := firstChoiceState base (entryAt table 448 k) s
    let u := noEarlierState base (i.peer j).check (i.peer k).check (previousState base (i.peer k).check t)
    if earlier i j k then rememberState base (entryAt table 448 j) u else u

theorem prefer_run {p : Placement} {s : Machine} {base stop : Word} {table : Word} {i : Input} {j : Nat}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 49))
    (ptr : s.regs.get? .x18 = some (entryAt table 448 j))
    (winner : s.regs.get? .x21 = some (bestBefore i table j))
    (clock : s.regs.get? .x5 = some (i.peer j).check) (due : (i.peer j).due i.now)
    (valid : ∀ k < j, entryAt table 448 k ≠ 0)
    (time : ∀ k, oldest i j = some k → mappedBytes (view p s) (entryAt table 448 k + 128) 8 = (i.peer k).check)
    (grant : ∀ k < j, ∀ t, Kept s t → t.mem = s.mem → WordRead p t (entryAt table 448 k + 128)) :
    let t := preferenceState base table i j s
    BodyReplay base stop s (preferenceTrace base table i j) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base 53) ∧
    Chosen s t (bestBefore i table (j+1)) := by
  unfold preferenceState preferenceTrace
  unfold bestBefore at winner
  cases hit : oldest i j with
  | none =>
    rw [hit,bestAddress] at winner
    obtain ⟨r,k0⟩ := firstChoice_run region pc winner
    let t := firstChoiceState base 0 s
    have c : t.regs.get? .PC = some (sitePC base (firstChoiceTarget 0)) := read_put _ _ _
    rw [first_case,if_pos rfl] at c
    have pos : t.regs.get? .x18 = some (entryAt table 448 j) :=
      (branch_reg _ _ _ (by decide) (by decide)).trans ptr
    obtain ⟨m,h⟩ := remember_run (s := t) (fun v g e => region v (k0.trans g) e) c pos
    rw [choose_first table due hit]
    refine ⟨r.append m,k0.trans h,read_put _ _ _,?_⟩
    constructor
    · rfl
    all_goals simp (disch := decide) only [rememberState,firstChoiceState,advance_other,branch_reg]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  | some k =>
    have lt := previous_small hit
    rw [hit,bestAddress] at winner
    obtain ⟨r,k0⟩ := firstChoice_run region pc winner
    let t := firstChoiceState base (entryAt table 448 k) s
    have c : t.regs.get? .PC = some (sitePC base (firstChoiceTarget (entryAt table 448 k))) := read_put _ _ _
    rw [first_case,if_neg (valid k lt)] at c
    have best : t.regs.get? .x21 = some (entryAt table 448 k) :=
      (branch_reg _ _ _ (by decide) (by decide)).trans winner
    obtain ⟨u,k1⟩ := previous_run (s := t) (word := (i.peer k).check)
      (fun v g e => region v (k0.trans g) e) c best
      (fun v g e => grant k lt v (k0.trans g) e) (time k hit)
    have kt := k0.trans k1
    have stamp : (previousState base (i.peer k).check t).regs.get? .x5 = some (i.peer j).check :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((branch_reg _ _ _ (by decide) (by decide)).trans clock)
    obtain ⟨v,k2⟩ := noEarlier_run (endAt := (i.peer k).check) (fun v g e => region v (kt.trans g) e)
      (read_put _ _ _) stamp ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    have kv := kt.trans k2
    have head := r.append (u.append v)
    let w := noEarlierState base (i.peer j).check (i.peer k).check (previousState base (i.peer k).check t)
    have e : w.regs.get? .PC = some (sitePC base (noEarlierNext (i.peer j).check (i.peer k).check)) := read_put _ _ _
    rw [prefer_case] at e
    dsimp only
    by_cases better : earlier i j k
    · rw [if_pos better] at e
      rw [if_pos better,if_pos better,choose_earlier table due hit better]
      have ptr' : w.regs.get? .x18 = some (entryAt table 448 j) := by
        simp (disch := decide) only [w,noEarlierState,previousState,t,firstChoiceState,branch_reg,advance_other,ptr]
      obtain ⟨m,h⟩ := remember_run (s := w) (fun y g e => region y (kv.trans g) e) e ptr'
      refine ⟨head.append m,kv.trans h,read_put _ _ _,?_⟩
      constructor
      · rfl
      all_goals simp (disch := decide) only [rememberState,noEarlierState,previousState,firstChoiceState,advance_other,branch_reg]
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    · rw [if_neg better] at e
      rw [if_neg better,if_neg better,keep_old table due hit better]
      refine ⟨head,kv,e,?_⟩
      constructor
      · rfl
      all_goals simp (disch := decide) only [noEarlierState,previousState,firstChoiceState,advance_other,branch_reg]
      exact winner

end Discv5.Timers.RISCV64
