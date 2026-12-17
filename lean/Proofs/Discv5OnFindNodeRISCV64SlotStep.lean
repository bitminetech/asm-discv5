import Proofs.Discv5OnFindNodeRISCV64Member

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

def memberTarget (n : Address) : SiteIndex := if n = 1#64 then 110 else 88

def stepTrace (base : Address) := [mark base 107,mark base 108,mark base 109]

def stepped (base slot n : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 108) .x23 (slot+448)
  let u := advanceData t (sitePC base 109) .x24 (n-1#64)
  branchState u (sitePC base (memberTarget n))

theorem step_run {p : Placement} {s : Machine} {base stop slot n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 107))
    (arg : s.regs.get? .x23 = some slot) (count : s.regs.get? .x24 = some n) :
    BodyReplay base stop s (stepTrace base) (stepped base slot n s) ∧
      Kept s (stepped base slot n s) := by
  let t := advanceData s (sitePC base 108) .x23 (slot+448)
  let u := advanceData t (sitePC base 109) .x24 (n-1#64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [mark base 107] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 107 pc
      (.Regidx 23) (.Regidx 23) 448 slot rfl arg
    rw [registerStep,fallPC,pc_add _ 107 108 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 108] u := by
    have src : t.regs.get? .x24 = some n :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
    have run := add_register_immediate (region _ kt rfl) 108 (read_put _ _ _)
      (.Regidx 24) (.Regidx 24) 4095 n rfl src
    have eq : n + (4095 : BitVec 12).signExtend 64 = n - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [registerStep,fallPC,pc_add _ 108 109 _ rfl,eq] at run
    exact run
  have edge : sitePC base 109 + (-70 : BitVec 13).signExtend 64 = sitePC base 88 :=
    pc_add base 109 88 _ rfl
  have fall : fallPC base 109 = sitePC base 110 := pc_add base 109 110 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 109) rfl) rfl
  have src : u.regs.get? .x24 = some (n-1#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have path := branch_register (region u ku rfl) 109 (read_put _ _ _) next.compressed
    (.Regidx 24) (.Regidx 0) (-70) .BNE rfl (n-1#64) 0 src rfl (by rw [edge]; exact site_even next 88)
  dsimp only at path
  have pick : branchTaken .BNE (n-1#64) 0 = decide (n ≠ 1#64) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,BitVec.sub_eq_iff_eq_add]
  rw [edge,fall,pick] at path
  refine ⟨a.append (b.append ?_),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold stepped memberTarget
  by_cases h : n = 1#64
  · rw [if_pos h]
    rw [if_neg (by simp [h])] at path
    exact path
  · rw [if_neg h]
    rw [if_pos (by simp [h])] at path
    exact path

end Discv5.OnFindNode.RISCV64
