import Proofs.Discv5OnFindNodeRISCV64Kind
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

def duplicateNext (pos endAt : Address) : SiteIndex :=
  if (pos == endAt) then 33 else 55

def duplicateState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (duplicateNext pos endAt))

def duplicateTrace (base : Address) := [mark base 54]

theorem duplicate_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 54)) (count : s.regs.get? .x28 = some pos) (bound : s.regs.get? .x22 = some endAt) :
    BodyReplay base stop s (duplicateTrace base) (duplicateState base pos endAt s) ∧
      Kept s (duplicateState base pos endAt s) := by
  have edge : sitePC base 54 + ((-68) : BitVec 13).signExtend 64 = sitePC base 33 :=
    pc_add base 54 33 _ rfl
  have fall : fallPC base 54 = sitePC base 55 := pc_add base 54 55 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 54) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 54 pc next.compressed
    (.Regidx 28) (.Regidx 22) (-68) .BEQ rfl pos endAt count bound (by rw [edge]; exact site_even next 33)
  dsimp only at path
  have pick : branchTaken .BEQ pos endAt = (pos == endAt) := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold duplicateState duplicateNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def mismatchNext (pos endAt : Address) : SiteIndex :=
  if !(pos == endAt) then 107 else 100

def mismatchState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (mismatchNext pos endAt))

def mismatchTrace (base : Address) := [mark base 99]

theorem mismatch_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 99)) (count : s.regs.get? .x10 = some pos) (bound : s.regs.get? .x22 = some endAt) :
    BodyReplay base stop s (mismatchTrace base) (mismatchState base pos endAt s) ∧
      Kept s (mismatchState base pos endAt s) := by
  have edge : sitePC base 99 + ((26) : BitVec 13).signExtend 64 = sitePC base 107 :=
    pc_add base 99 107 _ rfl
  have fall : fallPC base 99 = sitePC base 100 := pc_add base 99 100 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 99) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 99 pc next.compressed
    (.Regidx 10) (.Regidx 22) (26) .BNE rfl pos endAt count bound (by rw [edge]; exact site_even next 107)
  dsimp only at path
  have pick : branchTaken .BNE pos endAt = !(pos == endAt) := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold mismatchState mismatchNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnFindNode.RISCV64
