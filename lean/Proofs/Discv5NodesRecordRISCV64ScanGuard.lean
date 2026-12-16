import Proofs.Discv5NodesRecordRISCV64ScanStart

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


def countTarget (status : Address) : SiteIndex := if status ≠ 0#64 then 83 else 133

def countBranchTrace (base : Address) := [mark base 82]

def countBranch (base status : Address) (s : Machine) := branchState s (sitePC base (countTarget status))

theorem count_branch {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 82)) (reg : s.regs.get? .x6 = some status) :
    BodyReplay base stop s (countBranchTrace base) (countBranch base status s) ∧ Kept s (countBranch base status s) ∧
    (countBranch base status s).regs.get? .PC = some (sitePC base (countTarget status)) := by
  have edge : sitePC base 82 + (164#13).signExtend 64 = sitePC base 133 := pc_add base 82 133 _ rfl
  have fall : fallPC base 82 = sitePC base 83 := pc_add base 82 83 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 82) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 82 pc next.compressed
    (.Regidx 6) (.Regidx 0) 164#13 .BEQ rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 133)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold countBranch countTarget
  by_cases ok : status ≠ 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,(show status = 0#64 from Classical.byContradiction ok)])] at path
    exact path

end Discv5.NodesRecord.RISCV64
