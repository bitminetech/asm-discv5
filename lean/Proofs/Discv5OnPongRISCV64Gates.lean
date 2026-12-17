import Proofs.Discv5OnPongRISCV64Word

namespace Discv5.OnPong.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def item_uintResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 99 else 24
def item_uintResultTrace (base : Address) := [mark base 23]
def item_uintResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (item_uintResultTarget answer))

theorem item_uintResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 23))
    (arg : s.regs.get? .x11 = some answer) :
    BodyReplay base stop s (item_uintResultTrace base) (item_uintResultState base answer s) ∧ Kept s (item_uintResultState base answer s) := by
  have edge : sitePC base 23 + (218 : BitVec 13).signExtend 64 = sitePC base 99 :=
    pc_add base 23 99 _ rfl
  have fall : fallPC base 23 = sitePC base 24 := pc_add base 23 24 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 23) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 23 pc next.compressed
    (.Regidx 11) (.Regidx 0) 218 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 99)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold item_uintResultState item_uintResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def request_matchResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 99 else 34
def request_matchResultTrace (base : Address) := [mark base 33]
def request_matchResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (request_matchResultTarget answer))

theorem request_matchResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (request_matchResultTrace base) (request_matchResultState base answer s) ∧ Kept s (request_matchResultState base answer s) := by
  have edge : sitePC base 33 + (188 : BitVec 13).signExtend 64 = sitePC base 99 :=
    pc_add base 33 99 _ rfl
  have fall : fallPC base 33 = sitePC base 34 := pc_add base 33 34 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 33) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 33 pc next.compressed
    (.Regidx 10) (.Regidx 0) 188 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 99)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold request_matchResultState request_matchResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def msg_field_4ResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 82 else 39
def msg_field_4ResultTrace (base : Address) := [mark base 38]
def msg_field_4ResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (msg_field_4ResultTarget answer))

theorem msg_field_4Result_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (msg_field_4ResultTrace base) (msg_field_4ResultState base answer s) ∧ Kept s (msg_field_4ResultState base answer s) := by
  have edge : sitePC base 38 + (130 : BitVec 13).signExtend 64 = sitePC base 82 :=
    pc_add base 38 82 _ rfl
  have fall : fallPC base 38 = sitePC base 39 := pc_add base 38 39 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 38) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 38 pc next.compressed
    (.Regidx 10) (.Regidx 0) 130 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 82)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold msg_field_4ResultState msg_field_4ResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def item_uint_6ResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 82 else 55
def item_uint_6ResultTrace (base : Address) := [mark base 54]
def item_uint_6ResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (item_uint_6ResultTarget answer))

theorem item_uint_6Result_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 54))
    (arg : s.regs.get? .x11 = some answer) :
    BodyReplay base stop s (item_uint_6ResultTrace base) (item_uint_6ResultState base answer s) ∧ Kept s (item_uint_6ResultState base answer s) := by
  have edge : sitePC base 54 + (84 : BitVec 13).signExtend 64 = sitePC base 82 :=
    pc_add base 54 82 _ rfl
  have fall : fallPC base 54 = sitePC base 55 := pc_add base 54 55 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 54) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 54 pc next.compressed
    (.Regidx 11) (.Regidx 0) 84 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 82)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold item_uint_6ResultState item_uint_6ResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def actionResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 82 else 63
def actionResultTrace (base : Address) := [mark base 62]
def actionResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (actionResultTarget answer))

theorem actionResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (actionResultTrace base) (actionResultState base answer s) ∧ Kept s (actionResultState base answer s) := by
  have edge : sitePC base 62 + (62 : BitVec 13).signExtend 64 = sitePC base 82 :=
    pc_add base 62 82 _ rfl
  have fall : fallPC base 62 = sitePC base 63 := pc_add base 62 63 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 62) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 62 pc next.compressed
    (.Regidx 10) (.Regidx 0) 62 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 82)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold actionResultState actionResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def node_findResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 99 else 90
def node_findResultTrace (base : Address) := [mark base 89]
def node_findResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (node_findResultTarget answer))

theorem node_findResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 89))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (node_findResultTrace base) (node_findResultState base answer s) ∧ Kept s (node_findResultState base answer s) := by
  have edge : sitePC base 89 + (28 : BitVec 13).signExtend 64 = sitePC base 99 :=
    pc_add base 89 99 _ rfl
  have fall : fallPC base 89 = sitePC base 90 := pc_add base 89 90 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 89) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 89 pc next.compressed
    (.Regidx 10) (.Regidx 0) 28 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 99)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold node_findResultState node_findResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnPong.RISCV64
