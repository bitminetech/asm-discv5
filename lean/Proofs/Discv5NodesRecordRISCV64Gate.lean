import Proofs.Discv5NodesRecordRISCV64Select

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


def endpointTarget (status : Address) : SiteIndex := if status ≠ 0#64 then 69 else 133

def endpointBranchTrace (base : Address) := [mark base 68]

def endpointBranch (base status : Address) (s : Machine) := branchState s (sitePC base (endpointTarget status))

theorem endpoint_branch {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 68)) (reg : s.regs.get? .x10 = some status) :
    BodyReplay base stop s (endpointBranchTrace base) (endpointBranch base status s) ∧ Kept s (endpointBranch base status s) ∧
    (endpointBranch base status s).regs.get? .PC = some (sitePC base (endpointTarget status)) := by
  have edge : sitePC base 68 + (212#13).signExtend 64 = sitePC base 133 := pc_add base 68 133 _ rfl
  have fall : fallPC base 68 = sitePC base 69 := pc_add base 68 69 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 68) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 68 pc next.compressed
    (.Regidx 10) (.Regidx 0) 212#13 .BEQ rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 133)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold endpointBranch endpointTarget
  by_cases ok : status ≠ 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,(show status = 0#64 from Classical.byContradiction ok)])] at path
    exact path

end Discv5.NodesRecord.RISCV64
