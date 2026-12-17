import Proofs.Discv5RequestEndRISCV64Purpose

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

def raised (v : BitVec 8) : Address := v.zeroExtend 64 + 1

theorem raised_nat (v : BitVec 8) : (raised v).toNat = v.toNat + 1 := by
  have := v.isLt
  rw [raised,BitVec.toNat_add,BitVec.zeroExtend,BitVec.toNat_setWidth]
  change (v.toNat % 2^64 + 1) % 2^64 = _
  omega

theorem raised_byte (v : BitVec 8) :
    (raised v).truncate 8 = BitVec.ofNat 8 (v.toNat+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate,BitVec.toNat_setWidth,raised_nat,BitVec.toNat_ofNat]

def increment (base : Address) (v : BitVec 8) (s : Machine) :=
  advanceData s (sitePC base 34) .x5 (raised v)

theorem increment_run {p : Placement} {s : Machine} {base stop : Address} {v : BitVec 8}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg : s.regs.get? .x5 = some (v.zeroExtend 64)) :
    BodyReplay base stop s [mark base 33] (increment base v s) := by
  have path := add_register_immediate entry 33 pc (.Regidx 5) (.Regidx 5) 1 (v.zeroExtend 64) rfl arg
  rw [registerStep,fallPC,pc_add _ 33 34 _ rfl] at path
  exact path
end Discv5.RequestEnd.RISCV64
