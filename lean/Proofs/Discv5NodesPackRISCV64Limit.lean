import Proofs.Discv5NodesPackRISCV64Dispatch

namespace Discv5.NodesPack.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def limitTarget (sum : Address) : SiteIndex := if 1000 < sum.toNat then 37 else 34
def limitTrace (base : Address) := [mark base 31,mark base 32,mark base 33]
def checked (base sum : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 32) .x5 sum
  let u := advanceData t (sitePC base 33) .x17 1000
  branchState u (sitePC base (limitTarget sum))

theorem limit_run {p : Placement} {s : Machine} {base stop bytes len : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 31))
    (used : s.regs.get? .x23 = some bytes) (size : s.regs.get? .x11 = some len) :
    BodyReplay base stop s (limitTrace base) (checked base (bytes+len) s) ∧
      Kept s (checked base (bytes+len) s) ∧
      (checked base (bytes+len) s).regs.get? .PC = some (sitePC base (limitTarget (bytes+len))) := by
  let sum := bytes + len
  let t := advanceData s (sitePC base 32) .x5 sum
  let u := advanceData t (sitePC base 33) .x17 1000
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [mark base 31] t := by
    have path := add_registers (region _ (.refl s) rfl) 31 pc (.Regidx 11) (.Regidx 23) (.Regidx 5)
      bytes len rfl used size
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at path
    exact path
  have b : BodyReplay base stop t [mark base 32] u := by
    have path := add_register_immediate (region _ kt rfl) 32 (read_put _ _ _) (.Regidx 0) (.Regidx 17)
      1000 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at path
    exact path
  have edge : sitePC base 33 + (10#13).signExtend 64 = sitePC base 37 := pc_add base 33 37 _ rfl
  have fall : fallPC base 33 = sitePC base 34 := pc_add base 33 34 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 33) rfl) rfl
  have lhs : u.regs.get? .x17 = some 1000 := by
    unfold u advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have rhs : u.regs.get? .x5 = some sum := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have path := branch_register (region u ku rfl) 33 (read_put _ _ _) next.compressed
    (.Regidx 17) (.Regidx 5) 10#13 .BLTU rfl 1000 sum lhs rhs (by rw [edge]; exact site_even next 37)
  dsimp only at path
  have order : branchTaken .BLTU 1000 sum = decide (1000 < sum.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
    omega
  rw [edge,fall,order] at path
  refine ⟨a.append (b.append ?_),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  change BodyReplay base stop u [mark base 33] (branchState u (sitePC base (limitTarget sum)))
  unfold limitTarget
  by_cases ok : 1000 < sum.toNat
  · rw [if_pos ok]
    rw [if_pos (by simp [ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_neg (by simp [ok])] at path
    exact path

end Discv5.NodesPack.RISCV64
