import Proofs.Discv5RequestEndRISCV64Increment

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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

def clockTrace (base work : Address) : List Access := [observe (sitePC base 35) (siteAt 35) (work+24#64)]

def clockState (base now : Address) (s : Machine) :=
  advanceData s (sitePC base 36) .x6 now

theorem clock_run {p : Placement} {s : Machine} {base stop work now : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 35))
    (arg : s.regs.get? .x26 = some work)
    (grant : WordRead p (put s .nextPC (fallPC base 35)) (work+24#64))
    (word : mappedBytes (view p s) (work+24#64) 8 = now) :
    BodyReplay base stop s (clockTrace base work) (clockState base now s) := by
  have addr : effectiveAddress s (siteAt 35) = work+24 := by
    change (s.regs.get? .x26).getD 0 + 24#64 = _
    rw [arg]
    rfl
  have path := load_dword entry 35 pc (.Regidx 26) (.Regidx 6) 24 work rfl arg grant
  dsimp only at path
  rw [observed,addr,show (24 : BitVec 12).signExtend 64 = 24#64 from rfl,word,
    registerStep,fallPC,pc_add _ 35 36 _ rfl] at path
  exact path

def timestampTrace (base q : Address) : List Access := [observe (sitePC base 36) (siteAt 36) (q+128#64)]

def timestampState (p : Placement) (base q v : Address) (s : Machine) :=
  storedWord p base 36 s (q+128#64) v

theorem timestamp_run {p : Placement} {s : Machine} {base stop q v : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 36))
    (arg : s.regs.get? .x20 = some q) (value : s.regs.get? .x6 = some v)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base 36)) (q+128#64) (p.physical (q+128#64)))
    (aligned : (q+128#64).toNat % 8 = 0) :
    BodyReplay base stop s (timestampTrace base q) (timestampState p base q v s) := by
  have path := store_dword entry 36 pc (.Regidx 6) (.Regidx 20) 128 q v rfl arg value grant aligned
  have loc : effectiveAddress s (siteAt 36) = (q+128#64) := by
    change (s.regs.get? .x20).getD 0 + 128#64 = _
    rw [arg]
    rfl
  dsimp only at path
  rw [observed,loc] at path
  exact path

def answerTrace (base q : Address) : List Access := [observe (sitePC base 64) (siteAt 64) (q+104#64)]

def answerState (p : Placement) (base q v : Address) (s : Machine) :=
  storedWord p base 64 s (q+104#64) v

theorem answer_run {p : Placement} {s : Machine} {base stop q v : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 64))
    (arg : s.regs.get? .x10 = some q) (value : s.regs.get? .x5 = some v)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base 64)) (q+104#64) (p.physical (q+104#64)))
    (aligned : (q+104#64).toNat % 8 = 0) :
    BodyReplay base stop s (answerTrace base q) (answerState p base q v s) := by
  have path := store_dword entry 64 pc (.Regidx 5) (.Regidx 10) 104 q v rfl arg value grant aligned
  have loc : effectiveAddress s (siteAt 64) = (q+104#64) := by
    change (s.regs.get? .x10).getD 0 + 104#64 = _
    rw [arg]
    rfl
  dsimp only at path
  rw [observed,loc] at path
  exact path

end Discv5.RequestEnd.RISCV64
