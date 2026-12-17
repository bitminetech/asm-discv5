import Proofs.Discv5RequestsResendRISCV64Marker

namespace Discv5.RequestsResend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def selfTarget (slot peer : Address) : SiteIndex := if (slot == peer) then 49 else 22
def selfTrace (base : Address) := [mark base 21]
def selfState (base slot peer : Address) (s : Machine) := branchState s (sitePC base (selfTarget slot peer))

theorem self_run {p : Placement} {s : Machine} {base stop slot peer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (arg : s.regs.get? .x18 = some slot) (orig : s.regs.get? .x9 = some peer) :
    BodyReplay base stop s (selfTrace base) (selfState base slot peer s) ∧ Kept s (selfState base slot peer s) := by
  have edge : sitePC base 21 + (90 : BitVec 13).signExtend 64 = sitePC base 49 :=
    pc_add base 21 49 _ rfl
  have fall : fallPC base 21 = sitePC base 22 := pc_add base 21 22 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 21) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 21 pc next.compressed
    (.Regidx 18) (.Regidx 9) 90 .BEQ rfl slot peer arg orig
    (by rw [edge]; exact site_even next 49)
  dsimp only at path
  have pick : branchTaken .BEQ slot peer = (slot == peer) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold selfState selfTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def nodeResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 49 else 30
def nodeResultTrace (base : Address) := [mark base 29]
def nodeResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (nodeResultTarget answer))

theorem nodeResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (nodeResultTrace base) (nodeResultState base answer s) ∧ Kept s (nodeResultState base answer s) := by
  have edge : sitePC base 29 + (64 : BitVec 13).signExtend 64 = sitePC base 49 :=
    pc_add base 29 49 _ rfl
  have fall : fallPC base 29 = sitePC base 30 := pc_add base 29 30 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 29) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 29 pc next.compressed
    (.Regidx 10) (.Regidx 0) 64 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 49)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold nodeResultState nodeResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def endpointResultTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 49 else 35
def endpointResultTrace (base : Address) := [mark base 34]
def endpointResultState (base answer : Address) (s : Machine) := branchState s (sitePC base (endpointResultTarget answer))

theorem endpointResult_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg : s.regs.get? .x10 = some answer) :
    BodyReplay base stop s (endpointResultTrace base) (endpointResultState base answer s) ∧ Kept s (endpointResultState base answer s) := by
  have edge : sitePC base 34 + (46 : BitVec 13).signExtend 64 = sitePC base 49 :=
    pc_add base 34 49 _ rfl
  have fall : fallPC base 34 = sitePC base 35 := pc_add base 34 35 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 34) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 34 pc next.compressed
    (.Regidx 10) (.Regidx 0) 46 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 49)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold endpointResultState endpointResultTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.RequestsResend.RISCV64
