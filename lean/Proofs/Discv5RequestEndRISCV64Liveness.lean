import Proofs.Discv5RequestEndRISCV64Threshold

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

def liveTestTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 41 else 39
def liveTestTrace (base : Address) := [mark base 38]
def liveTestState (base answer : Address) (s : Machine) := branchState s (sitePC base (liveTestTarget answer))

theorem liveTest_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38))
    (arg : s.regs.get? .x6 = some answer) :
    BodyReplay base stop s (liveTestTrace base) (liveTestState base answer s) ∧ Kept s (liveTestState base answer s) := by
  have edge : sitePC base 38 + (10 : BitVec 13).signExtend 64 = sitePC base 41 :=
    pc_add base 38 41 _ rfl
  have fall : fallPC base 38 = sitePC base 39 := pc_add base 38 39 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 38) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 38 pc next.compressed
    (.Regidx 6) (.Regidx 0) 10 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 41)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold liveTestState liveTestTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.RequestEnd.RISCV64
