import Proofs.Discv5RequestEndRISCV64Select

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

variable {p : Placement} {s : Machine} {base stop : Address}

theorem capture_run {peer : Address} (entry : Ready p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25)) (arg : s.regs.get? .x10 = some peer) :
    BodyReplay base stop s [mark base 25] (advanceData s (sitePC base 26) .x20 peer) := by
  have run := move_register entry 25 pc (.Regidx 10) (.Regidx 20) peer rfl arg
  rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
  exact run

theorem one_run (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 28)) :
    BodyReplay base stop s [mark base 28] (advanceData s (sitePC base 29) .x5 1) := by
  have run := add_register_immediate entry 28 pc (.Regidx 0) (.Regidx 5) 1 0 rfl rfl
  rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
  exact run

end Discv5.RequestEnd.RISCV64
