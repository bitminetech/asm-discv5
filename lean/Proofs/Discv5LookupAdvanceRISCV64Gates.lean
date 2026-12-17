import Proofs.Discv5LookupAdvanceRISCV64Word

namespace Discv5.LookupAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def request_startResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 66 else 62
def request_startResultTrace (base : Address) := [mark base 61]
def request_startResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (request_startResultTarget answer))

theorem request_startResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 61))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (request_startResultTrace base) (request_startResultState base answer s) ∧ Kept s (request_startResultState base answer s) := by
  have edge : sitePC base 61 + (12 : BitVec 13).signExtend 64 = sitePC base 66 :=
    pc_add base 61 66 _ rfl
  have fall : fallPC base 61 = sitePC base 62 := pc_add base 61 62 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 61) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 61 pc next.compressed
    (.Regidx 10) (.Regidx 0) 12 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 66)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold request_startResultState request_startResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.LookupAdvance.RISCV64
