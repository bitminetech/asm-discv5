import Proofs.Discv5NodesPackRISCV64Calls

namespace Discv5.NodesPack.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def loopTarget (lo hi : Address) : SiteIndex := if hi.toNat ≤ lo.toNat then 37 else 23

def selectTrace (base : Address) := [mark base 22]

def tested (base lo hi : Address) (s : Machine) := branchState s (sitePC base (loopTarget lo hi))

theorem select_run {p : Placement} {s : Machine} {base stop lo hi : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22)) (idx : s.regs.get? .x20 = some lo) (limit : s.regs.get? .x9 = some hi) :
    BodyReplay base stop s (selectTrace base) (tested base lo hi s) ∧ Kept s (tested base lo hi s) ∧
    (tested base lo hi s).regs.get? .PC = some (sitePC base (loopTarget lo hi)) := by
  have edge : sitePC base 22 + (46#13).signExtend 64 = sitePC base 37 := pc_add base 22 37 _ rfl
  have fall : fallPC base 22 = sitePC base 23 := pc_add base 22 23 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 22) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 22 pc next.compressed
    (.Regidx 20) (.Regidx 9) 46#13 .BGEU rfl lo hi idx limit (by rw [edge]; exact site_even next 37)
  dsimp only at path
  have order : branchTaken .BGEU lo hi = decide (hi.toNat ≤ lo.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,order] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold tested loopTarget
  by_cases ok : hi.toNat ≤ lo.toNat
  · rw [if_pos ok]
    rw [if_pos (by simp [ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_neg (by simp [ok])] at path
    exact path

end Discv5.NodesPack.RISCV64
