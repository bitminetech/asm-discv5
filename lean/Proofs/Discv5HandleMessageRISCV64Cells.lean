import Proofs.Discv5HandleMessageRISCV64Word

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.RISCV64 (put_replace)

theorem jumpAt {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop) (i j : SiteIndex) (pc : s.regs.get? .PC = some (sitePC base i))
    (imm : BitVec 21)
    (op : (siteAt i).scalar = .JAL (imm,.Regidx 0))
    (target : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 =
      BitVec.ofNat 64 (siteAt j).offset)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC base i)) =
      .ok true (put s .nextPC (fallPC base i))) (fixed : i.val ≠ 44 := by decide) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (branchState s (sitePC base j)) := by
  let ready := put s .nextPC (fallPC base i)
  have pc' : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have next : ready.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  have dest := pc_add base i j _ target
  have grant := permit_jump ready (sitePC base i + imm.signExtend 64)
    (by rw [dest]; exact site_even entry j) zca
  rw [dest] at grant
  have jump : (jump_to (sitePC base i + sign_extend (m := 64) imm)).run ready =
      .ok (.Retire_Success ()) (put s .nextPC (sitePC base j)) := by
    change (jump_to (sitePC base i + imm.signExtend 64)).run ready = _
    rw [dest,grant]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace s .nextPC (fallPC base i) _)
  have write (t : Machine) : (wX_bits (.Regidx 0) (fallPC base i)).run t = .ok () t := rfl
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC (sitePC base j)) := by
    rw [op]
    change (execute_JAL imm (.Regidx 0)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc',
      run_read ready .nextPC _ next, jump, write]
  exact retire_at entry i pc effect (read_put _ _ _) fixed

open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_word_result word_vmem_from_RAM branchTaken)

open Discv5.SetEndpoint.RISCV64 (assignGPR assignGPR_nextPC assignGPR_run)

theorem upper_register {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (imm : BitVec 20) (dst : regidx)
    (op : (siteAt i).scalar = .UTYPE (imm, dst, .LUI)) (fixed : i.val ≠ 44 := by decide) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)]
      (registerStep base i t dst ((imm ++ 0#12).signExtend 64)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst ((imm ++ 0#12).signExtend 64)
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_UTYPE imm dst .LUI).run prepared = _
    simp only [execute_UTYPE,run_bind,run_pure,assignGPR_run,RETIRE_SUCCESS,update]
    rfl
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _)) fixed

theorem advance_here (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (other : r ≠ .PC) : (advanceData s pc r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ other).trans (read_put _ _ _)

theorem advance_pc (s : Machine) (pc : Address) (r : Register) (v : RegisterType r) :
    (advanceData s pc r v).regs.get? .PC = some pc := read_put _ _ _

end Discv5.HandleMessage.RISCV64
