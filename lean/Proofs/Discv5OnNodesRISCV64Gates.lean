import Proofs.Discv5OnNodesRISCV64Word

namespace Discv5.OnNodes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def item_uintResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 114 else 24
def item_uintResultTrace (base : Address) := [mark base 23]
def item_uintResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (item_uintResultTarget answer))

theorem item_uintResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 23))
    (arg : s.regs.get? .x11 = some answer) :
    BodyReplay base stop s (item_uintResultTrace base) (item_uintResultState base answer s) ∧ Kept s (item_uintResultState base answer s) := by
  have edge : sitePC base 23 + (264 : BitVec 13).signExtend 64 = sitePC base 114 :=
    pc_add base 23 114 _ rfl
  have fall : fallPC base 23 = sitePC base 24 := pc_add base 23 24 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 23) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 23 pc next.compressed
    (.Regidx 11) (.Regidx 0) 264 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 114)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold item_uintResultState item_uintResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def msg_field_2ResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 114 else 29
def msg_field_2ResultTrace (base : Address) := [mark base 28]
def msg_field_2ResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (msg_field_2ResultTarget answer))

theorem msg_field_2Result_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 28))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (msg_field_2ResultTrace base) (msg_field_2ResultState base answer s) ∧ Kept s (msg_field_2ResultState base answer s) := by
  have edge : sitePC base 28 + (250 : BitVec 13).signExtend 64 = sitePC base 114 :=
    pc_add base 28 114 _ rfl
  have fall : fallPC base 28 = sitePC base 29 := pc_add base 28 29 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 28) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 28 pc next.compressed
    (.Regidx 10) (.Regidx 0) 250 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 114)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold msg_field_2ResultState msg_field_2ResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def request_matchResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 114 else 42
def request_matchResultTrace (base : Address) := [mark base 41]
def request_matchResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (request_matchResultTarget answer))

theorem request_matchResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 41))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (request_matchResultTrace base) (request_matchResultState base answer s) ∧ Kept s (request_matchResultState base answer s) := by
  have edge : sitePC base 41 + (210 : BitVec 13).signExtend 64 = sitePC base 114 :=
    pc_add base 41 114 _ rfl
  have fall : fallPC base 41 = sitePC base 42 := pc_add base 41 42 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 41) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 41 pc next.compressed
    (.Regidx 10) (.Regidx 0) 210 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 114)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold request_matchResultState request_matchResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnNodes.RISCV64
