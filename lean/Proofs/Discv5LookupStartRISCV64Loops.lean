import Proofs.Discv5LookupStartRISCV64Table

namespace Discv5.LookupStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def loopTarget (n : Address) : SiteIndex := if n = 1#64 then 26 else 21

def advanceTrace (base : Address) := [mark base 23,mark base 24,mark base 25]

def advanced (base slot n : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 24) .x18 (slot+1848)
  let u := advanceData t (sitePC base 25) .x19 (n-1#64)
  branchState u (sitePC base (loopTarget n))

theorem advance_run {p : Placement} {s : Machine} {base stop slot n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 23))
    (arg : s.regs.get? .x18 = some slot) (count : s.regs.get? .x19 = some n) :
    BodyReplay base stop s (advanceTrace base) (advanced base slot n s) ∧
      Kept s (advanced base slot n s) := by
  let t := advanceData s (sitePC base 24) .x18 (slot+1848)
  let u := advanceData t (sitePC base 25) .x19 (n-1#64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [mark base 23] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 23 pc
      (.Regidx 18) (.Regidx 18) 1848 slot rfl arg
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 24] u := by
    have src : t.regs.get? .x19 = some n :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
    have run := add_register_immediate (region _ kt rfl) 24 (read_put _ _ _)
      (.Regidx 19) (.Regidx 19) 4095 n rfl src
    have eq : n + (4095 : BitVec 12).signExtend 64 = n - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [registerStep,fallPC,pc_add _ 24 25 _ rfl,eq] at run
    exact run
  have edge : sitePC base 25 + (-14 : BitVec 13).signExtend 64 = sitePC base 21 :=
    pc_add base 25 21 _ rfl
  have fall : fallPC base 25 = sitePC base 26 := pc_add base 25 26 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 25) rfl) rfl
  have src : u.regs.get? .x19 = some (n-1#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have path := branch_register (region u ku rfl) 25 (read_put _ _ _) next.compressed
    (.Regidx 19) (.Regidx 0) (-14) .BNE rfl (n-1#64) 0 src rfl (by rw [edge]; exact site_even next 21)
  dsimp only at path
  have pick : branchTaken .BNE (n-1#64) 0 = decide (n ≠ 1#64) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,BitVec.sub_eq_iff_eq_add]
  rw [edge,fall,pick] at path
  refine ⟨a.append (b.append ?_),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold advanced loopTarget
  by_cases h : n = 1#64
  · rw [if_pos h]
    rw [if_neg (by simp [h])] at path
    exact path
  · rw [if_neg h]
    rw [if_pos (by simp [h])] at path
    exact path

def memberTarget (n : Address) : SiteIndex := if n = 1#64 then 55 else 45

def stepTrace (base : Address) := [mark base 52,mark base 53,mark base 54]

def stepped (base slot n : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 53) .x20 (slot+448)
  let u := advanceData t (sitePC base 54) .x21 (n-1#64)
  branchState u (sitePC base (memberTarget n))

theorem step_run {p : Placement} {s : Machine} {base stop slot n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 52))
    (arg : s.regs.get? .x20 = some slot) (count : s.regs.get? .x21 = some n) :
    BodyReplay base stop s (stepTrace base) (stepped base slot n s) ∧
      Kept s (stepped base slot n s) := by
  let t := advanceData s (sitePC base 53) .x20 (slot+448)
  let u := advanceData t (sitePC base 54) .x21 (n-1#64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [mark base 52] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 52 pc
      (.Regidx 20) (.Regidx 20) 448 slot rfl arg
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 53] u := by
    have src : t.regs.get? .x21 = some n :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
    have run := add_register_immediate (region _ kt rfl) 53 (read_put _ _ _)
      (.Regidx 21) (.Regidx 21) 4095 n rfl src
    have eq : n + (4095 : BitVec 12).signExtend 64 = n - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [registerStep,fallPC,pc_add _ 53 54 _ rfl,eq] at run
    exact run
  have edge : sitePC base 54 + (-26 : BitVec 13).signExtend 64 = sitePC base 45 :=
    pc_add base 54 45 _ rfl
  have fall : fallPC base 54 = sitePC base 55 := pc_add base 54 55 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 54) rfl) rfl
  have src : u.regs.get? .x21 = some (n-1#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have path := branch_register (region u ku rfl) 54 (read_put _ _ _) next.compressed
    (.Regidx 21) (.Regidx 0) (-26) .BNE rfl (n-1#64) 0 src rfl (by rw [edge]; exact site_even next 45)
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

end Discv5.LookupStart.RISCV64
