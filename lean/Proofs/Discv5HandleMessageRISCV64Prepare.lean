import Proofs.Discv5HandleMessageRISCV64Context
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc store_word_result assignGPR
  assignGPR_nextPC assignGPR_run)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

open Discv5.Bucket.RISCV64 (put_replace)

def childPC (base : Address) (child : Child) := base - childOffset child

def called (s : Machine) (dest ret : Address) :=
  put (put (put s .nextPC dest) .x1 ret) .PC dest

theorem call {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop) (i j : SiteIndex) (pc : s.regs.get? .PC = some (sitePC base i))
    (child : Child) (imm : BitVec 21)
    (op : (siteAt i).scalar = .JAL (imm,.Regidx 1))
    (edge : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset)
    (target : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = -childOffset child)
    (aligned : Sail.BitVec.access (childPC base child) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC base i)) =
      .ok true (put s .nextPC (fallPC base i))) (fixed : i.val ≠ 44 := by decide) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (called s (childPC base child) (sitePC base j)) := by
  let ready := put s .nextPC (fallPC base i)
  have pc' : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : fallPC base i = sitePC base j := pc_add base i j _ edge
  have next : ready.regs.get? .nextPC = some (sitePC base j) :=
    (read_put _ _ _).trans (congrArg some ret)
  have dest : sitePC base i + imm.signExtend 64 = childPC base child := by
    rw [sitePC,BitVec.add_assoc,target,childPC,BitVec.sub_eq_add_neg]
  have grant := permit_jump ready (sitePC base i + imm.signExtend 64) (by rw [dest]; exact aligned) zca
  rw [dest] at grant
  have jump : (jump_to (sitePC base i + sign_extend (m := 64) imm)).run ready =
      .ok (.Retire_Success ()) (put s .nextPC (childPC base child)) := by
    change (jump_to (sitePC base i + imm.signExtend 64)).run ready = _
    rw [dest,grant]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace s .nextPC (fallPC base i) _)
  have write (t : Machine) : (wX_bits (.Regidx 1) (sitePC base j)).run t =
      .ok () (put t .x1 (sitePC base j)) := rfl
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (put (put s .nextPC (childPC base child)) .x1 (sitePC base j)) := by
    rw [op]
    change (execute_JAL imm (.Regidx 1)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc',
      run_read ready .nextPC _ next, jump, write]
  exact retire_at entry i pc effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) fixed

end Discv5.HandleMessage.RISCV64
