import Proofs.Discv5OnPingRISCV64Calls

namespace Discv5.OnPing.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {p : Placement} {s : Machine} {base stop origin value : Address}

theorem read24 (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 24))
    (arg : s.regs.get? .x26 = some origin)
    (input : WordRead p (put s .nextPC (fallPC base 24)) (origin+8#64))
    (word : mappedBytes (view p s) (origin+8#64) 8 = value) :
    BodyReplay base stop s [observe (sitePC base 24) (siteAt 24) (origin+8#64)]
      (advanceData s (sitePC base 25) .x5 value) := by
  have path := load_dword entry 24 pc (.Regidx 26) (.Regidx 5) 8 origin rfl arg input
  have load : mappedBytes (view p s) (origin+(8 : BitVec 12).signExtend 64) 8 = value := word
  have addr : effectiveAddress s (siteAt 24) = origin+8#64 := by
    change (s.regs.get? .x26).getD 0 + (8 : BitVec 12).signExtend 64 = _
    rw [arg]; rfl
  dsimp only at path
  rw [observed,addr,load,registerStep,fallPC,pc_add _ 24 25 _ rfl] at path
  exact path

theorem read25 (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 25))
    (arg : s.regs.get? .x5 = some origin)
    (input : WordRead p (put s .nextPC (fallPC base 25)) (origin+104#64))
    (word : mappedBytes (view p s) (origin+104#64) 8 = value) :
    BodyReplay base stop s [observe (sitePC base 25) (siteAt 25) (origin+104#64)]
      (advanceData s (sitePC base 26) .x11 value) := by
  have path := load_dword entry 25 pc (.Regidx 5) (.Regidx 11) 104 origin rfl arg input
  have load : mappedBytes (view p s) (origin+(104 : BitVec 12).signExtend 64) 8 = value := word
  have addr : effectiveAddress s (siteAt 25) = origin+104#64 := by
    change (s.regs.get? .x5).getD 0 + (104 : BitVec 12).signExtend 64 = _
    rw [arg]; rfl
  dsimp only at path
  rw [observed,addr,load,registerStep,fallPC,pc_add _ 25 26 _ rfl] at path
  exact path

theorem read28 (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 28))
    (arg : s.regs.get? .x18 = some origin)
    (input : WordRead p (put s .nextPC (fallPC base 28)) (origin+8#64))
    (word : mappedBytes (view p s) (origin+8#64) 8 = value) :
    BodyReplay base stop s [observe (sitePC base 28) (siteAt 28) (origin+8#64)]
      (advanceData s (sitePC base 29) .x5 value) := by
  have path := load_dword entry 28 pc (.Regidx 18) (.Regidx 5) 8 origin rfl arg input
  have load : mappedBytes (view p s) (origin+(8 : BitVec 12).signExtend 64) 8 = value := word
  have addr : effectiveAddress s (siteAt 28) = origin+8#64 := by
    change (s.regs.get? .x18).getD 0 + (8 : BitVec 12).signExtend 64 = _
    rw [arg]; rfl
  dsimp only at path
  rw [observed,addr,load,registerStep,fallPC,pc_add _ 28 29 _ rfl] at path
  exact path

theorem read34 (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg : s.regs.get? .x18 = some origin)
    (input : WordRead p (put s .nextPC (fallPC base 34)) (origin+0#64))
    (word : mappedBytes (view p s) (origin+0#64) 8 = value) :
    BodyReplay base stop s [observe (sitePC base 34) (siteAt 34) (origin+0#64)]
      (advanceData s (sitePC base 35) .x11 value) := by
  have path := load_dword entry 34 pc (.Regidx 18) (.Regidx 11) 0 origin rfl arg input
  have load : mappedBytes (view p s) (origin+(0 : BitVec 12).signExtend 64) 8 = value := word
  have addr : effectiveAddress s (siteAt 34) = origin+0#64 := by
    change (s.regs.get? .x18).getD 0 + (0 : BitVec 12).signExtend 64 = _
    rw [arg]; rfl
  dsimp only at path
  rw [observed,addr,load,registerStep,fallPC,pc_add _ 34 35 _ rfl] at path
  exact path

end Discv5.OnPing.RISCV64
