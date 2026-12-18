import ImportedProofs.Discv5OnHandshake.RISCV64Gates
import ImportedProofs.Discv5OnHandshake.RISCV64Args

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

/-- Construct the exact ENR scratch capacity from the literal five. -/
theorem capacity_run {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 30))
    (value : s.regs.get? .x5 = some 5) :
    BodyReplay base stop s [mark base 30] (advanceData s (sitePC base 31) .x5 10240) := by
  let t := put s .nextPC (fallPC base 30)
  have arg : t.regs.get? .x5 = some 5 := (read_put_other _ _ _ _ (by decide)).trans value
  have read : (rX_bits (.Regidx 5)).run t = .ok 5 t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x5 5 arg]
  have shifted : (executeScalar (siteAt 30).scalar).run t =
      .ok (.Retire_Success ()) (put t .x5 10240) := by
    change (execute_SHIFTIOP 11 (.Regidx 5) (.Regidx 5) .SLLI).run t = _
    simp only [execute_SHIFTIOP, run_bind, read, run_pure]
    rfl
  have step := retire_at entry 30 pc shifted
    (resumeAt := fallPC base 30) ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  dsimp only [t,fallPC] at step
  rw [pc_add _ 30 31 _ rfl] at step
  exact step

end Discv5.OnHandshake.RISCV64
