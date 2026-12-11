import Proofs.Discv5NodeAddRISCV64EndpointSafety
import Proofs.Discv5NodeAddRISCV64Branch

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (branchTaken)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def endpointStatus : SiteIndex := ⟨20, by decide⟩
def restoreStart : SiteIndex := ⟨110, by decide⟩

theorem post_endpoint_branch {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (frame : Frame p s t) (pc : t.regs.get? .PC = some (resumePC base 38))
    (status : Address) (known : t.regs.get? .x10 = some status) :
    let target : Address := if status = 0 then base + 324#64 else base + 46#64
    let u := branchState t target
    NativeStep base t (observed t (sitePC base endpointStatus) (siteAt endpointStatus)) u ∧
    Frame p s u ∧ u.regs.get? .PC = some target ∧ u.regs.get? .x10 = some status ∧ u.mem = t.mem := by
  have linked : sitePC base endpointStatus + (282 : BitVec 13).signExtend 64 = sitePC base restoreStart := by
    change base + 42#64 + 282#64 = base + 324#64
    rw [BitVec.add_assoc]
    rfl
  have aligned := linked.symm ▸ site_aligned entry restoreStart
  have fallthrough : fallPC base endpointStatus = base + 46#64 := by
    change base + 42#64 + 4#64 = base + 46#64
    rw [BitVec.add_assoc]
    rfl
  have choose : (if branchTaken .BEQ status 0 then
        sitePC base endpointStatus + (282 : BitVec 13).signExtend 64 else fallPC base endpointStatus) =
      if status = 0 then base + 324#64 else base + 46#64 := by
    rw [linked, fallthrough]
    by_cases zero : status = 0 <;> simp [branchTaken, zero] <;> rfl
  have step := branch_register entry frame endpointStatus pc (.Regidx 10) (.Regidx 0)
    282 .BEQ rfl status 0 known rfl aligned
  dsimp only at step ⊢
  rw [choose] at step
  exact ⟨step, branch_frame frame _, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans known), rfl⟩

end Discv5.NodeAdd.RISCV64
