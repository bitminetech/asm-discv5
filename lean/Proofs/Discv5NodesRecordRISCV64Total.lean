import Proofs.Discv5NodesRecordRISCV64Loop

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def totalTarget (size : Address) : SiteIndex := if 300 < size.toNat then 133 else 32

def totalTrace (base : Address) := [mark base 29,mark base 30,mark base 31]

def measured (s : Machine) (base size : Address) :=
  let a := advanceData s (sitePC base 30) .x22 size
  let b := advanceData a (sitePC base 31) .x17 300#64
  branchState b (sitePC base (totalTarget size))

theorem total_run {p : Placement} {s : Machine} {base stop n k : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29))
    (payload : s.regs.get? .x7 = some n) (header : s.regs.get? .x21 = some k) :
    BodyReplay base stop s (totalTrace base) (measured s base (n+k)) ∧
    Kept s (measured s base (n+k)) ∧
    (measured s base (n+k)).regs.get? .PC = some (sitePC base (totalTarget (n+k))) := by
  let a := advanceData s (sitePC base 30) .x22 (n+k)
  let b := advanceData a (sitePC base 31) .x17 300#64
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have r29 : BodyReplay base stop s [mark base 29] a := by
    have run := add_registers (region s (.refl s) rfl) 29 pc (.Regidx 21) (.Regidx 7) (.Regidx 22)
      n k rfl payload header
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have r30 : BodyReplay base stop a [mark base 30] b := by
    have run := add_register_immediate (region a ka rfl) 30 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 300 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at run
    exact run
  have r31 : BodyReplay base stop b [mark base 31] (measured s base (n+k)) := by
    have left : b.regs.get? .x17 = some 300#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : b.regs.get? .x22 = some (n+k) := by
      unfold b a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put]
    have edge : sitePC base 31 + (332 : BitVec 13).signExtend 64 = sitePC base 133 :=
      pc_add base 31 133 _ rfl
    have fall : fallPC base 31 = sitePC base 32 := pc_add base 31 32 _ rfl
    have next := region _ (kept_put kb .nextPC (fallPC base 31) rfl) rfl
    have run := branch_register (region b kb rfl) 31 (read_put _ _ _) next.compressed
      (.Regidx 17) (.Regidx 22) 332 .BLTU rfl 300#64 (n+k) left right
      (by rw [edge]; exact site_even next 133)
    have test : branchTaken .BLTU 300#64 (n+k) = decide (300 < (n+k).toNat) := by
      apply Bool.eq_iff_iff.mpr
      simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
      omega
    dsimp only at run
    rw [test,edge,fall] at run
    unfold measured totalTarget
    by_cases high : 300 < (n+k).toNat
    · rw [if_pos high]
      rw [if_pos (decide_eq_true high)] at run
      exact run
    · rw [if_neg high]
      rw [if_neg (fun yes => high (of_decide_eq_true yes))] at run
      exact run
  exact ⟨r29.append (r30.append r31),kept_put (kept_put kb .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

end Discv5.NodesRecord.RISCV64
