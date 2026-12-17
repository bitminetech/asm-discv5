import Proofs.Discv5LookupAdvanceRISCV64Cycle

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


def limitNext (pos : Address) : SiteIndex :=
  if decide (3 ≤ pos.toNat) then 66 else 51

def limitState (base pos : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 50) .x17 3) (sitePC base (limitNext pos))

def limitTrace (base : Address) := [mark base 49,mark base 50]

theorem limit_run {p : Placement} {s : Machine} {base stop pos : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 49)) (count : s.regs.get? .x18 = some pos) :
    BodyReplay base stop s (limitTrace base) (limitState base pos s) ∧
      Kept s (limitState base pos s) := by
  let t := advanceData s (sitePC base 50) .x17 3
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 49] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 49 pc
      (.Regidx 0) (.Regidx 17) 3 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 49 50 _ rfl] at run
    exact run
  have idx : t.regs.get? .x18 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
  have h : t.regs.get? .x17 = some 3#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 50 + (44 : BitVec 13).signExtend 64 = sitePC base 66 :=
    pc_add base 50 66 _ rfl
  have fall : fallPC base 50 = sitePC base 51 := pc_add base 50 51 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 50) rfl) rfl
  have path := branch_register (region t kt rfl) 50 (read_put _ _ _) next.compressed
    (.Regidx 18) (.Regidx 17) 44 .BGEU rfl pos 3#64 idx h (by rw [edge]; exact site_even next 66)
  dsimp only at path
  have pick : branchTaken .BGEU pos 3#64 = decide (3 ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold limitState limitNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.LookupAdvance.RISCV64
