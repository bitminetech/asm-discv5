import Proofs.Discv5NodesRecordRISCV64LookupCalls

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


def lookupTarget (status : Address) : SiteIndex := if status ≠ 0#64 then 112 else 125

def lookupBranchTrace (base : Address) := [mark base 111]

def lookupBranch (base status : Address) (s : Machine) := branchState s (sitePC base (lookupTarget status))

theorem lookup_branch {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 111)) (reg : s.regs.get? .x19 = some status) :
    BodyReplay base stop s (lookupBranchTrace base) (lookupBranch base status s) ∧ Kept s (lookupBranch base status s) ∧
    (lookupBranch base status s).regs.get? .PC = some (sitePC base (lookupTarget status)) := by
  have edge : sitePC base 111 + (40#13).signExtend 64 = sitePC base 125 := pc_add base 111 125 _ rfl
  have fall : fallPC base 111 = sitePC base 112 := pc_add base 111 112 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 111) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 111 pc next.compressed
    (.Regidx 19) (.Regidx 0) 40#13 .BEQ rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 125)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold lookupBranch lookupTarget
  by_cases ok : status ≠ 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,(show status = 0#64 from Classical.byContradiction ok)])] at path
    exact path

def findTarget (status : Address) : SiteIndex := if status = 0#64 then 116 else 125

def findBranchTrace (base : Address) := [mark base 115]

def findBranch (base status : Address) (s : Machine) := branchState s (sitePC base (findTarget status))

theorem find_branch {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 115)) (reg : s.regs.get? .x10 = some status) :
    BodyReplay base stop s (findBranchTrace base) (findBranch base status s) ∧ Kept s (findBranch base status s) ∧
    (findBranch base status s).regs.get? .PC = some (sitePC base (findTarget status)) := by
  have edge : sitePC base 115 + (28#13).signExtend 64 = sitePC base 125 := pc_add base 115 125 _ rfl
  have fall : fallPC base 115 = sitePC base 116 := pc_add base 115 116 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 115) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 115 pc next.compressed
    (.Regidx 10) (.Regidx 0) 28#13 .BNE rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 125)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold findBranch findTarget
  by_cases ok : status = 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,ok])] at path
    exact path

end Discv5.NodesRecord.RISCV64
