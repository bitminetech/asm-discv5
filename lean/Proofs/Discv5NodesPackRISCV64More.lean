import Proofs.Discv5NodesPackRISCV64Seq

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

def repeatTarget (lo hi : Address) : SiteIndex := if lo.toNat < hi.toNat then 20 else 46

def repeatTrace (base : Address) := [mark base 45]

def retested (base lo hi : Address) (s : Machine) := branchState s (sitePC base (repeatTarget lo hi))

theorem repeat_run {p : Placement} {s : Machine} {base stop lo hi : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45)) (idx : s.regs.get? .x20 = some lo) (limit : s.regs.get? .x9 = some hi) :
    BodyReplay base stop s (repeatTrace base) (retested base lo hi s) ∧ Kept s (retested base lo hi s) ∧
    (retested base lo hi s).regs.get? .PC = some (sitePC base (repeatTarget lo hi)) := by
  have edge : sitePC base 45 + (-70#13).signExtend 64 = sitePC base 20 := pc_add base 45 20 _ rfl
  have fall : fallPC base 45 = sitePC base 46 := pc_add base 45 46 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 45) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 45 pc next.compressed
    (.Regidx 20) (.Regidx 9) (-70#13) .BLTU rfl lo hi idx limit (by rw [edge]; exact site_even next 20)
  dsimp only at path
  have order : branchTaken .BLTU lo hi = decide (lo.toNat < hi.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
  rw [edge,fall,order] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold retested repeatTarget
  by_cases ok : lo.toNat < hi.toNat
  · rw [if_pos ok]
    rw [if_pos (by simp [ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_neg (by simp [ok])] at path
    exact path

end Discv5.NodesPack.RISCV64
