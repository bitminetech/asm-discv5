import Proofs.Discv5OnFindNodeRISCV64Word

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

open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_word_result word_vmem_from_RAM branchTaken)


theorem shift_left_3 {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt i).scalar = .SHIFTIOP (3, src, dst, .SLLI))
    (known : decodeGPR t src = some value) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)]
      (registerStep base i t dst (value <<< 3)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (value <<< 3)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_SHIFTIOP 3 src dst .SLLI).run prepared = _
    have read := read_gpr_known _ _ _ input
    simp only [execute_SHIFTIOP,run_bind,read,run_pure]
    rw [assignGPR_run]
    rfl
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem shift_left_5 {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt i).scalar = .SHIFTIOP (5, src, dst, .SLLI))
    (known : decodeGPR t src = some value) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)]
      (registerStep base i t dst (value <<< 5)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (value <<< 5)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_SHIFTIOP 5 src dst .SLLI).run prepared = _
    have read := read_gpr_known _ _ _ input
    simp only [execute_SHIFTIOP,run_bind,read,run_pure]
    rw [assignGPR_run]
    rfl
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem shift_right_five {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt i).scalar = .SHIFTIOP (5, src, dst, .SRLI))
    (known : decodeGPR t src = some value) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)]
      (registerStep base i t dst (value >>> 5)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (value >>> 5)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_SHIFTIOP 5 src dst .SRLI).run prepared = _
    have read := read_gpr_known _ _ _ input
    simp only [execute_SHIFTIOP,run_bind,read,run_pure]
    rw [assignGPR_run]
    rfl
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

end Discv5.OnFindNode.RISCV64
