import Proofs.Discv5OnPingRISCV64Calls

namespace Discv5.OnPing.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def statusTarget (status : Address) : SiteIndex := if status = 0#64 then 40 else 21

def selectTrace (base : Address) := [mark base 20]

def tested (base status : Address) (s : Machine) := branchState s (sitePC base (statusTarget status))

theorem select_run {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20)) (reg : s.regs.get? .x11 = some status) :
    BodyReplay base stop s (selectTrace base) (tested base status s) ∧ Kept s (tested base status s) ∧
    (tested base status s).regs.get? .PC = some (sitePC base (statusTarget status)) := by
  have edge : sitePC base 20 + (64#13).signExtend 64 = sitePC base 40 := pc_add base 20 40 _ rfl
  have fall : fallPC base 20 = sitePC base 21 := pc_add base 20 21 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 20) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 20 pc next.compressed
    (.Regidx 11) (.Regidx 0) 64#13 .BEQ rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 40)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold tested statusTarget
  by_cases ok : status = 0#64
  · rw [if_pos ok]
    rw [if_pos (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path

end Discv5.OnPing.RISCV64
