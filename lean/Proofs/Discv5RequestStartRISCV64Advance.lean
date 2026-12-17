import Proofs.Discv5RequestStartRISCV64Table

namespace Discv5.RequestStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def loopTarget (n : Address) : SiteIndex := if n = 1#64 then 29 else 24

def advanceTrace (base : Address) := [mark base 26,mark base 27,mark base 28]

def advanced (base slot n : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 27) .x21 (slot+152)
  let u := advanceData t (sitePC base 28) .x22 (n-1#64)
  branchState u (sitePC base (loopTarget n))

theorem advance_run {p : Placement} {s : Machine} {base stop slot n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 26))
    (arg : s.regs.get? .x21 = some slot) (count : s.regs.get? .x22 = some n) :
    BodyReplay base stop s (advanceTrace base) (advanced base slot n s) ∧
      Kept s (advanced base slot n s) := by
  let t := advanceData s (sitePC base 27) .x21 (slot+152)
  let u := advanceData t (sitePC base 28) .x22 (n-1#64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [mark base 26] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 26 pc
      (.Regidx 21) (.Regidx 21) 152 slot rfl arg
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 27] u := by
    have src : t.regs.get? .x22 = some n :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
    have run := add_register_immediate (region _ kt rfl) 27 (read_put _ _ _)
      (.Regidx 22) (.Regidx 22) 4095 n rfl src
    have eq : n + (4095 : BitVec 12).signExtend 64 = n - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl,eq] at run
    exact run
  have edge : sitePC base 28 + (-14 : BitVec 13).signExtend 64 = sitePC base 24 :=
    pc_add base 28 24 _ rfl
  have fall : fallPC base 28 = sitePC base 29 := pc_add base 28 29 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 28) rfl) rfl
  have src : u.regs.get? .x22 = some (n-1#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have path := branch_register (region u ku rfl) 28 (read_put _ _ _) next.compressed
    (.Regidx 22) (.Regidx 0) (-14) .BNE rfl (n-1#64) 0 src rfl (by rw [edge]; exact site_even next 24)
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

end Discv5.RequestStart.RISCV64
