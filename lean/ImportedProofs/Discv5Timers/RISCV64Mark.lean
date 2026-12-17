import ImportedProofs.Discv5Timers.RISCV64Reschedule

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

theorem allocated_run {p : Placement} {base stop : Word} {s : Machine} {answer : Word}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 63))
    (status : s.regs.get? .x10 = some answer) :
    let t := request_startResultState base answer s
    BodyReplay base stop s (request_startResultTrace base) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base (if answer = 0 then 70 else 64)) ∧ Held s t := by
  obtain ⟨r,h⟩ := request_startResult_run region pc status
  rw [← allocation_case]
  refine ⟨r,h,read_put _ _ _,?_⟩
  constructor
  · rfl
  all_goals simp (disch := decide) only [request_startResultState,branch_reg]

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)
open Discv5.StoreBE.RISCV64 (patchRAM)

theorem set_reg (p : Placement) (base : Word) (i : SiteIndex) (s : Machine) (addr value : Word)
    (r : Register) (h : r ≠ .PC) (g : r ≠ .nextPC) :
    (stored8 p base i s addr value).regs.get? r = s.regs.get? r := by
  unfold stored8
  rw [read_put_other _ _ _ _ h]
  exact read_put_other _ _ _ _ g

def markFlag (p : Placement) (base node : Word) (s : Machine) :=
  setPendingState p base node 1 (busyState base s)

def markTrace (base node : Word) :=
  (busyTrace base ++ setPendingTrace base node) ++
    (addDelayTrace base ++ retryTrace base node)

def markState (p : Placement) (base node now : Word) (s : Machine) :=
  retryState p base node (now+30000)
    (addDelayState base now (markFlag p base node s))

theorem mark_run {p : Placement} {base stop : Word} {s : Machine} {node now : Word}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 64))
    (ptr : s.regs.get? .x21 = some (node)) (clock : s.regs.get? .x20 = some (now))
    (set : OrdinaryWrite (put (busyState base s) .nextPC (fallPC base 65))
      (node+108) (p.physical (node+108)) 1)
    (after : ∀ t, Kept (markFlag p base node s) t → t.mem = (markFlag p base node s).mem →
      Ready p t base stop)
    (grant : OrdinaryWordWrite (put (addDelayState base now (markFlag p base node s)) .nextPC (fallPC base 69))
      (node+128) (p.physical (node+128))) (aligned : (node+128).toNat % 8 = 0) :
    let t := markState p base node now s
    BodyReplay base stop s (markTrace base node) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base 70) ∧
    t.mem = (patchWord (patchRAM s (p.physical (node+108)) 1) (p.physical (node+128)) (now+30000)).mem ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  obtain ⟨r0,k0⟩ := busy_run region pc
  have loc : (busyState base s).regs.get? .x21 = some node :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  have r1 := setPending_run (v5 := 1) (fun t a e => region t (k0.trans a) e) (read_put _ _ _)
    loc ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) set
  let u := markFlag p base node s
  have ku : Kept s u := by
    apply kept_put _ _ _ rfl
    have h := kept_put k0 .nextPC (fallPC base 65) rfl
    exact ⟨h.registers,h.tags,h.effects,h.cycles,h.choices⟩
  have stamp : u.regs.get? .x20 = some now := by
    simp (disch := decide) only [u,markFlag,setPendingState,set_reg,busyState,advance_other,clock]
  have upc : u.regs.get? .PC = some (sitePC base 66) := by
    rw [← show fallPC base 65 = sitePC base 66 from pc_add _ _ _ _ rfl]
    exact read_put _ _ _
  obtain ⟨r2,k2⟩ := addDelay_run after upc stamp
  let v := addDelayState base now u
  have loc' : v.regs.get? .x21 = some node := by
    simp (disch := decide) only [v,addDelayState,u,markFlag,setPendingState,set_reg,busyState,advance_other,ptr]
  have value : v.regs.get? .x5 = some (now + 30000) := by
    rw [BitVec.add_comm now]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have r3 := retry_run (s := v) (fun t a e => after t (k2.trans a) e) (read_put _ _ _) loc' value grant aligned
  refine ⟨(r0.append r1).append (r2.append r3),(ku.trans k2).trans (stored_kept _ _ _ _ _ _),?_,rfl,?_,?_,?_,?_⟩
  · rw [← show fallPC base 69 = sitePC base 70 from pc_add _ _ _ _ rfl]
    exact read_put _ _ _
  all_goals simp (disch := decide) only [markState,retryState,stored_reg,addDelayState,markFlag,
    setPendingState,set_reg,busyState,advance_other]

end Discv5.Timers.RISCV64
