import Proofs.Discv5OnFindNodeRISCV64Transfer
namespace Discv5.OnFindNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem advance_here (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (other : r ≠ .PC) : (advanceData s pc r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ other).trans (read_put _ _ _)

theorem advance_pc (s : Machine) (pc : Address) (r : Register) (v : RegisterType r) :
    (advanceData s pc r v).regs.get? .PC = some pc := read_put _ _ _

end Discv5.OnFindNode.RISCV64
