import Proofs.Discv5RequestEndRISCV64Fields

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

def purposeTrace (base q : Address) : List Access := [observe (sitePC base 18) (siteAt 18) (q+126#64)]

def purposeState (base : Address) (v : BitVec 8) (s : Machine) :=
  advanceData s (sitePC base 19) .x19 (v.zeroExtend 64)

theorem purpose_run {p : Placement} {s : Machine} {base stop q : Address} {v : BitVec 8}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 18))
    (arg : s.regs.get? .x9 = some q)
    (grant : ByteRead p (put s .nextPC (fallPC base 18)) (q+126#64))
    (word : mappedBytes (view p s) (q+126#64) 1 = v) :
    BodyReplay base stop s (purposeTrace base q) (purposeState base v s) := by
  have path := load_byte entry 18 pc (.Regidx 9) (.Regidx 19) 126 q rfl arg grant
  have loc : effectiveAddress s (siteAt 18) = (q+126#64) := by
    change (s.regs.get? .x9).getD 0 + 126#64 = _
    rw [arg]
    rfl
  dsimp only at path
  rw [observed,loc,show (126 : BitVec 12).signExtend 64 = 126#64 from rfl,word,
    registerStep,fallPC,pc_add _ 18 19 _ rfl] at path
  exact path

def failureTrace (base q : Address) : List Access := [observe (sitePC base 32) (siteAt 32) (q+107#64)]

def failureState (base : Address) (v : BitVec 8) (s : Machine) :=
  advanceData s (sitePC base 33) .x5 (v.zeroExtend 64)

theorem failure_run {p : Placement} {s : Machine} {base stop q : Address} {v : BitVec 8}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 32))
    (arg : s.regs.get? .x20 = some q)
    (grant : ByteRead p (put s .nextPC (fallPC base 32)) (q+107#64))
    (word : mappedBytes (view p s) (q+107#64) 1 = v) :
    BodyReplay base stop s (failureTrace base q) (failureState base v s) := by
  have path := load_byte entry 32 pc (.Regidx 20) (.Regidx 5) 107 q rfl arg grant
  have loc : effectiveAddress s (siteAt 32) = (q+107#64) := by
    change (s.regs.get? .x20).getD 0 + 107#64 = _
    rw [arg]
    rfl
  dsimp only at path
  rw [observed,loc,show (107 : BitVec 12).signExtend 64 = 107#64 from rfl,word,
    registerStep,fallPC,pc_add _ 32 33 _ rfl] at path
  exact path

def liveTrace (base q : Address) : List Access := [observe (sitePC base 37) (siteAt 37) (q+106#64)]

def liveState (base : Address) (v : BitVec 8) (s : Machine) :=
  advanceData s (sitePC base 38) .x6 (v.zeroExtend 64)

theorem live_run {p : Placement} {s : Machine} {base stop q : Address} {v : BitVec 8}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 37))
    (arg : s.regs.get? .x20 = some q)
    (grant : ByteRead p (put s .nextPC (fallPC base 37)) (q+106#64))
    (word : mappedBytes (view p s) (q+106#64) 1 = v) :
    BodyReplay base stop s (liveTrace base q) (liveState base v s) := by
  have path := load_byte entry 37 pc (.Regidx 20) (.Regidx 6) 106 q rfl arg grant
  have loc : effectiveAddress s (siteAt 37) = (q+106#64) := by
    change (s.regs.get? .x20).getD 0 + 106#64 = _
    rw [arg]
    rfl
  dsimp only at path
  rw [observed,loc,show (106 : BitVec 12).signExtend 64 = 106#64 from rfl,word,
    registerStep,fallPC,pc_add _ 37 38 _ rfl] at path
  exact path

def indexTrace (base q : Address) : List Access := [observe (sitePC base 47) (siteAt 47) (q+127#64)]

def indexState (base : Address) (v : BitVec 8) (s : Machine) :=
  advanceData s (sitePC base 48) .x5 (v.zeroExtend 64)

theorem index_run {p : Placement} {s : Machine} {base stop q : Address} {v : BitVec 8}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 47))
    (arg : s.regs.get? .x9 = some q)
    (grant : ByteRead p (put s .nextPC (fallPC base 47)) (q+127#64))
    (word : mappedBytes (view p s) (q+127#64) 1 = v) :
    BodyReplay base stop s (indexTrace base q) (indexState base v s) := by
  have path := load_byte entry 47 pc (.Regidx 9) (.Regidx 5) 127 q rfl arg grant
  have loc : effectiveAddress s (siteAt 47) = (q+127#64) := by
    change (s.regs.get? .x9).getD 0 + 127#64 = _
    rw [arg]
    rfl
  dsimp only at path
  rw [observed,loc,show (127 : BitVec 12).signExtend 64 = 127#64 from rfl,word,
    registerStep,fallPC,pc_add _ 47 48 _ rfl] at path
  exact path

end Discv5.RequestEnd.RISCV64
