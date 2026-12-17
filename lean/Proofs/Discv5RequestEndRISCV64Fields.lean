import Proofs.Discv5RequestEndRISCV64Choice

namespace Discv5.RequestEnd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)

def freeTrace (base q : Address) : List Access := [observe (sitePC base 17) (siteAt 17) (q+124#64)]

def freeState (p : Placement) (base q : Address) (s : Machine) :=
  stored8 p base 17 s (q+124#64) 0

theorem free_run {p : Placement} {s : Machine} {base stop q : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 17))
    (arg : s.regs.get? .x9 = some q)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base 17)) (q+124#64) (p.physical (q+124#64)) 1) :
    BodyReplay base stop s (freeTrace base q) (freeState p base q s) := by
  have path := store8 entry 17 pc (.Regidx 0) (.Regidx 9) 124 q 0 rfl arg rfl grant
  have loc : effectiveAddress s (siteAt 17) = (q+124#64) := by
    change (s.regs.get? .x9).getD 0 + 124#64 = _
    rw [arg]
    rfl
  rw [observed,loc] at path
  exact path

def finishCheckTrace (base q : Address) : List Access := [observe (sitePC base 26) (siteAt 26) (q+108#64)]

def finishCheckState (p : Placement) (base q : Address) (s : Machine) :=
  stored8 p base 26 s (q+108#64) 0

theorem finishCheck_run {p : Placement} {s : Machine} {base stop q : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 26))
    (arg : s.regs.get? .x20 = some q)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base 26)) (q+108#64) (p.physical (q+108#64)) 1) :
    BodyReplay base stop s (finishCheckTrace base q) (finishCheckState p base q s) := by
  have path := store8 entry 26 pc (.Regidx 0) (.Regidx 20) 108 q 0 rfl arg rfl grant
  have loc : effectiveAddress s (siteAt 26) = (q+108#64) := by
    change (s.regs.get? .x20).getD 0 + 108#64 = _
    rw [arg]
    rfl
  rw [observed,loc] at path
  exact path

def setLiveTrace (base q : Address) : List Access := [observe (sitePC base 29) (siteAt 29) (q+106#64)]

def setLiveState (p : Placement) (base q : Address) (s : Machine) :=
  stored8 p base 29 s (q+106#64) 1

theorem setLive_run {p : Placement} {s : Machine} {base stop q : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 29))
    (arg : s.regs.get? .x20 = some q)
    (input : s.regs.get? .x5 = some 1)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base 29)) (q+106#64) (p.physical (q+106#64)) 1) :
    BodyReplay base stop s (setLiveTrace base q) (setLiveState p base q s) := by
  have path := store8 entry 29 pc (.Regidx 5) (.Regidx 20) 106 q 1 rfl arg input grant
  have loc : effectiveAddress s (siteAt 29) = (q+106#64) := by
    change (s.regs.get? .x20).getD 0 + 106#64 = _
    rw [arg]
    rfl
  rw [observed,loc] at path
  exact path

def resetCountTrace (base q : Address) : List Access := [observe (sitePC base 30) (siteAt 30) (q+107#64)]

def resetCountState (p : Placement) (base q : Address) (s : Machine) :=
  stored8 p base 30 s (q+107#64) 0

theorem resetCount_run {p : Placement} {s : Machine} {base stop q : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 30))
    (arg : s.regs.get? .x20 = some q)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base 30)) (q+107#64) (p.physical (q+107#64)) 1) :
    BodyReplay base stop s (resetCountTrace base q) (resetCountState p base q s) := by
  have path := store8 entry 30 pc (.Regidx 0) (.Regidx 20) 107 q 0 rfl arg rfl grant
  have loc : effectiveAddress s (siteAt 30) = (q+107#64) := by
    change (s.regs.get? .x20).getD 0 + 107#64 = _
    rw [arg]
    rfl
  rw [observed,loc] at path
  exact path

def setCountTrace (base q : Address) : List Access := [observe (sitePC base 34) (siteAt 34) (q+107#64)]

def setCountState (p : Placement) (base q v : Address) (s : Machine) :=
  stored8 p base 34 s (q+107#64) v

theorem setCount_run {p : Placement} {s : Machine} {base stop q v : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg : s.regs.get? .x20 = some q)
    (input : s.regs.get? .x5 = some v)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base 34)) (q+107#64) (p.physical (q+107#64)) 1) :
    BodyReplay base stop s (setCountTrace base q) (setCountState p base q v s) := by
  have path := store8 entry 34 pc (.Regidx 5) (.Regidx 20) 107 q v rfl arg input grant
  have loc : effectiveAddress s (siteAt 34) = (q+107#64) := by
    change (s.regs.get? .x20).getD 0 + 107#64 = _
    rw [arg]
    rfl
  rw [observed,loc] at path
  exact path

end Discv5.RequestEnd.RISCV64
