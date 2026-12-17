import Proofs.Discv5RequestEndRISCV64Timestamp

namespace Discv5.RequestEnd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def thresholdJump (v : BitVec 8) := decide (v.toNat + 1 < 3)
def thresholdTarget (v : BitVec 8) : SiteIndex := if thresholdJump v then 68 else 41
def thresholdTrace (base : Address) : List Access := [mark base 39,mark base 40]

private theorem thresholdTest : ∀ v : BitVec 8, branchTaken .BLTU (raised v) 3 = thresholdJump v := by
  decide +kernel

def thresholdState (base : Address) (v : BitVec 8) (s : Machine) :=
  branchState (advanceData s (sitePC base 40) .x17 3) (sitePC base (thresholdTarget v))

theorem threshold_run {p : Placement} {s : Machine} {base stop : Address} {v : BitVec 8}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 39)) (arg : s.regs.get? .x5 = some (raised v)) :
    BodyReplay base stop s (thresholdTrace base) (thresholdState base v s) ∧ Kept s (thresholdState base v s) := by
  let u := advanceData s (sitePC base 40) .x17 3
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 39] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 39 pc
      (.Regidx 0) (.Regidx 17) 3 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have left : u.regs.get? .x5 = some (raised v) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 3 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 40 + (88 : BitVec 13).signExtend 64 = sitePC base 68 :=
    pc_add base 40 68 _ rfl
  have fall : fallPC base 40 = sitePC base 41 := pc_add base 40 41 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 40) rfl) rfl
  have path := branch_register (region u ku rfl) 40 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 88 .BLTU rfl (raised v) 3 left right
    (by rw [edge]; exact site_even next 68)
  dsimp only at path
  rw [edge,fall,thresholdTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold thresholdState thresholdTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.RequestEnd.RISCV64
