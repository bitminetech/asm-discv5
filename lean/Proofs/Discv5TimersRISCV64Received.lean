import Proofs.Discv5TimersRISCV64Checks
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def answerCode (v : BitVec 8) : Address := if v == 0#8 then 0 else 1

open Discv5.SetEndpoint.RISCV64 (read_gpr_known decodeGPR_put_pc assignGPR)

def receivedState (base : Address) (v : BitVec 8) (s : Machine) :=
  advanceData s (sitePC base 27) .x12 (answerCode v)

theorem received_run {p : Placement} {s : Machine} {base stop : Address} {v : BitVec 8}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 26))
    (arg : s.regs.get? .x5 = some (v.zeroExtend 64)) :
    BodyReplay base stop s [mark base 26] (receivedState base v s) ∧ Kept s (receivedState base v s) := by
  let ready := put s .nextPC (fallPC base 26)
  have l : decodeGPR ready (.Regidx 0) = some 0 := rfl
  have r : decodeGPR ready (.Regidx 5) = some (v.zeroExtend 64) := (decodeGPR_put_pc _ _ _).trans arg
  have effect : (executeScalar (siteAt 26).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready (.Regidx 12) (answerCode v)) := by
    change (execute_RTYPE (.Regidx 5) (.Regidx 0) (.Regidx 12) .SLTU).run ready = _
    have less : zopz0zI_u (0 : Address) (v.zeroExtend 64) = (!(v == 0#8)) := by
      exact (by decide +kernel : ∀ w : BitVec 8, zopz0zI_u (0 : Address) (w.zeroExtend 64) = (!(w == 0#8))) v
    simp only [execute_RTYPE,run_bind,run_pure,read_gpr_known _ _ _ l,read_gpr_known _ _ _ r,less]
    unfold answerCode
    cases v == 0#8 <;> rfl
  have run := retire_at entry 26 pc effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  unfold ready at run
  rw [show fallPC base 26 = sitePC base 27 from pc_add _ 26 27 _ rfl] at run
  exact ⟨run,advance_kept (.refl s) _ _ _ rfl⟩

end Discv5.Timers.RISCV64
