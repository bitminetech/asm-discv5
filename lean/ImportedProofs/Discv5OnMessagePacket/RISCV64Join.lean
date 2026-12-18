import ImportedProofs.Discv5OnMessagePacket.RISCV64Start

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

theorem after_dispatch {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base (resumeSite .dispatch)))
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC base 37)) =
      .ok true (put s .nextPC (fallPC base 37))) :
    let t := branchState s (sitePC base 57)
    BodyReplay base stop s [observed s (sitePC base 37) (siteAt 37)] t ∧
    t.regs.get? .PC = some (base+150#64) ∧ t.mem = s.mem ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x10 = s.regs.get? .x10 := by
  refine ⟨jumpAt entry 37 57 pc 50 rfl rfl zca,?_,rfl,?_,?_⟩
  · exact read_put _ _ _
  all_goals simp (disch := decide) only [branchState,read_put_other]

end Discv5.OnMessagePacket.RISCV64
