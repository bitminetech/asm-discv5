import Proofs.Discv5NodesPackRISCV64More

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

def dispatchTarget (send : Address) : SiteIndex := if send = 0#64 then 45 else 39

def dispatchTrace (base : Address) := [mark base 38]

def dispatch (base send : Address) (s : Machine) := branchState s (sitePC base (dispatchTarget send))

theorem dispatch_run {p : Placement} {s : Machine} {base stop send : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38)) (mode : s.regs.get? .x18 = some send) :
    BodyReplay base stop s (dispatchTrace base) (dispatch base send s) ∧ Kept s (dispatch base send s) ∧
    (dispatch base send s).regs.get? .PC = some (sitePC base (dispatchTarget send)) := by
  have edge : sitePC base 38 + (18#13).signExtend 64 = sitePC base 45 := pc_add base 38 45 _ rfl
  have fall : fallPC base 38 = sitePC base 39 := pc_add base 38 39 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 38) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 38 pc next.compressed
    (.Regidx 18) (.Regidx 0) 18#13 .BEQ rfl send 0 mode rfl (by rw [edge]; exact site_even next 45)
  dsimp only at path
  have order : branchTaken .BEQ send 0 = decide (send = 0#64) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken]
  rw [edge,fall,order] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold dispatch dispatchTarget
  by_cases ok : send = 0#64
  · rw [if_pos ok]
    rw [if_pos (by simp [ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_neg (by simp [ok])] at path
    exact path

end Discv5.NodesPack.RISCV64
