import Proofs.Discv5NodesPackRISCV64Limit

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

open Discv5.Bucket.RISCV64 (put_replace)
variable {p : Placement} {s : Machine} {base stop sum lo : Address}

def nextLoop (base sum lo : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 35) .x23 sum
  let u := advanceData t (sitePC base 36) .x20 (lo+1)
  branchState u (sitePC base 22)

def nextTrace (base : Address) := [mark base 34,mark base 35,mark base 36]

theorem next_loop (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (res : s.regs.get? .x5 = some sum) (idx : s.regs.get? .x20 = some lo) :
    BodyReplay base stop s (nextTrace base) (nextLoop base sum lo s) ∧
      Kept s (nextLoop base sum lo s) := by
  let t := advanceData s (sitePC base 35) .x23 sum
  let u := advanceData t (sitePC base 36) .x20 (lo+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [mark base 34] t := by
    have path := move_register (region _ (.refl s) rfl) 34 pc (.Regidx 5) (.Regidx 23) sum rfl res
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at path
    exact path
  have b : BodyReplay base stop t [mark base 35] u := by
    have arg : t.regs.get? .x20 = some lo :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans idx
    have path := add_register_immediate (region _ kt rfl) 35 (read_put _ _ _) (.Regidx 20) (.Regidx 20)
      1 lo rfl arg
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at path
    exact path
  let v := put u .nextPC (fallPC base 36)
  have rv := region _ (kept_put ku .nextPC (fallPC base 36) rfl) rfl
  have here : v.regs.get? .PC = some (sitePC base 36) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 36 + (-44#21).signExtend 64 = sitePC base 22 := pc_add base 36 22 _ rfl
  have jump : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 36).scalar).run v =
      .ok (.Retire_Success ()) (put u .nextPC (sitePC base 22)) := by
    let imm : BitVec 21 := -44
    have dest : sitePC base 36 + sign_extend (m := 64) imm = sitePC base 22 := edge
    change (execute_JAL imm (.Regidx 0)).run v = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read v .nextPC (fallPC base 36) (read_put _ _ _),
      run_read v .PC _ here,dest,
      permit_jump v _ (site_even rv 22) rv.compressed]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put v .nextPC (sitePC base 22)) = _
    rw [show v = put u .nextPC (fallPC base 36) from rfl,put_replace]
  have d := retire_at (region _ ku rfl) 36 (read_put _ _ _) jump (read_put _ _ _)
  exact ⟨a.append (b.append d),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩

end Discv5.NodesPack.RISCV64
