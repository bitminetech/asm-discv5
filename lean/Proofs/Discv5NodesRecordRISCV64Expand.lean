import Proofs.Discv5NodesRecordRISCV64Length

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

open Discv5.NodeFind.RISCV64 (executeScalar)

private theorem shift_t0 (s : Machine) (a : Address) (value : s.regs.get? .x5 = some a) :
    (execute_SHIFTIOP 8 (.Regidx 5) (.Regidx 5) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x5 (a >>> 8)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok a s := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read s .x5 a value]
  simp only [execute_SHIFTIOP,run_bind,read,run_pure]
  rfl

def roundTrace (base : Address) := [mark base 26,mark base 27,mark base 28]

def roundTarget (a : Address) : SiteIndex := if a >>> 8 ≠ 0#64 then 26 else 29

def roundState (s : Machine) (base a k : Address) : Machine :=
  let x := advanceData s (sitePC base 27) .x21 (k+1)
  let y := advanceData x (sitePC base 28) .x5 (a >>> 8)
  branchState y (sitePC base (roundTarget a))

theorem round_run {p : Placement} {s : Machine} {base stop a k : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 26))
    (src : s.regs.get? .x5 = some a) (ctr : s.regs.get? .x21 = some k) :
    BodyReplay base stop s (roundTrace base) (roundState s base a k) ∧
      Kept s (roundState s base a k) := by
  let x := advanceData s (sitePC base 27) .x21 (k+1)
  let y := advanceData x (sitePC base 28) .x5 (a >>> 8)
  have kx : Kept s x := advance_kept (.refl s) _ _ _ rfl
  have ky : Kept s y := advance_kept kx _ _ _ rfl
  have r26 : BodyReplay base stop s [mark base 26] x := by
    have run := add_register_immediate (region s (.refl s) rfl) 26 pc
      (.Regidx 21) (.Regidx 21) 1 k rfl ctr
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have r27 : BodyReplay base stop x [mark base 27] y := by
    let t := put x .nextPC (fallPC base 27)
    have arg : t.regs.get? .x5 = some a := by
      unfold t x advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      exact src
    have op : (executeScalar (siteAt 27).scalar).run t =
        .ok (.Retire_Success ()) (put t .x5 (a >>> 8)) := shift_t0 t a arg
    have after : (put t .x5 (a >>> 8)).regs.get? .nextPC = some (fallPC base 27) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region x kx rfl) 27 (read_put _ _ _) op after
    unfold t fallPC at run
    rw [pc_add _ 27 28 _ rfl] at run
    exact run
  have r28 : BodyReplay base stop y [mark base 28] (roundState s base a k) := by
    have left : y.regs.get? .x5 = some (a >>> 8) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have edge : sitePC base 28 + (-6 : BitVec 13).signExtend 64 = sitePC base 26 :=
      pc_add base 28 26 _ rfl
    have fall : fallPC base 28 = sitePC base 29 := pc_add base 28 29 _ rfl
    have next := region _ (kept_put ky .nextPC (fallPC base 28) rfl) rfl
    have run := branch_register (region y ky rfl) 28 (read_put _ _ _) next.compressed
      (.Regidx 5) (.Regidx 0) (-6) .BNE rfl (a >>> 8) 0#64 left rfl
      (by rw [edge]; exact site_even next 26)
    have test : branchTaken .BNE (a >>> 8) 0#64 = decide (a >>> 8 ≠ 0#64) := by
      apply Bool.eq_iff_iff.mpr
      simp [branchTaken]
    dsimp only at run
    rw [test,edge,fall] at run
    unfold roundState roundTarget
    by_cases more : a >>> 8 ≠ 0#64
    · rw [if_pos more]
      rw [if_pos (decide_eq_true more)] at run
      exact run
    · rw [if_neg more]
      rw [if_neg (by simp [more])] at run
      exact run
  exact ⟨r26.append (r27.append r28),kept_put (kept_put ky .nextPC _ rfl) .PC _ rfl⟩

end Discv5.NodesRecord.RISCV64
