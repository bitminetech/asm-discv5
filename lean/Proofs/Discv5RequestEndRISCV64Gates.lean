import Proofs.Discv5RequestEndRISCV64Word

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

def node_findResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 68 else 25
def node_findResultTrace (base : Address) := [mark base 24]
def node_findResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (node_findResultTarget answer))

theorem node_findResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (node_findResultTrace base) (node_findResultState base answer s) ∧ Kept s (node_findResultState base answer s) := by
  have edge : sitePC base 24 + (140 : BitVec 13).signExtend 64 = sitePC base 68 :=
    pc_add base 24 68 _ rfl
  have fall : fallPC base 24 = sitePC base 25 := pc_add base 24 25 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 24) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 24 pc next.compressed
    (.Regidx 10) (.Regidx 0) 140 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 68)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold node_findResultState node_findResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def candidate_findResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 65 else 61
def candidate_findResultTrace (base : Address) := [mark base 60]
def candidate_findResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (candidate_findResultTarget answer))

theorem candidate_findResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 60))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (candidate_findResultTrace base) (candidate_findResultState base answer s) ∧ Kept s (candidate_findResultState base answer s) := by
  have edge : sitePC base 60 + (14 : BitVec 13).signExtend 64 = sitePC base 65 :=
    pc_add base 60 65 _ rfl
  have fall : fallPC base 60 = sitePC base 61 := pc_add base 60 61 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 60) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 60 pc next.compressed
    (.Regidx 10) (.Regidx 0) 14 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 65)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold candidate_findResultState candidate_findResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.RequestEnd.RISCV64
