import Proofs.Discv5OnFindNodeRISCV64Word

namespace Discv5.OnFindNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def msg_fieldResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 121 else 18
def msg_fieldResultTrace (base : Address) := [mark base 17]
def msg_fieldResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (msg_fieldResultTarget answer))

theorem msg_fieldResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 17))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (msg_fieldResultTrace base) (msg_fieldResultState base answer s) ∧ Kept s (msg_fieldResultState base answer s) := by
  have edge : sitePC base 17 + (322 : BitVec 13).signExtend 64 = sitePC base 121 :=
    pc_add base 17 121 _ rfl
  have fall : fallPC base 17 = sitePC base 18 := pc_add base 17 18 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 17) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 17 pc next.compressed
    (.Regidx 10) (.Regidx 0) 322 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 121)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold msg_fieldResultState msg_fieldResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def item_uintResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 121 else 41
def item_uintResultTrace (base : Address) := [mark base 40]
def item_uintResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (item_uintResultTarget answer))

theorem item_uintResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 40))
    (arg : s.regs.get? .x11 = some answer) :
    BodyReplay base stop s (item_uintResultTrace base) (item_uintResultState base answer s) ∧ Kept s (item_uintResultState base answer s) := by
  have edge : sitePC base 40 + (250 : BitVec 13).signExtend 64 = sitePC base 121 :=
    pc_add base 40 121 _ rfl
  have fall : fallPC base 40 = sitePC base 41 := pc_add base 40 41 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 40) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 40 pc next.compressed
    (.Regidx 11) (.Regidx 0) 250 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 121)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold item_uintResultState item_uintResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnFindNode.RISCV64
