import Proofs.Discv5NodesSendRISCV64Branch

namespace Discv5.NodesSend.RISCV64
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
variable {p : Placement} {s : Machine} {base stop ptr lo : Address}

def beginLoop (base ptr : Address) (s : Machine) := advanceData s (sitePC base 26) .x21 ptr

theorem begin_loop (ready : Ready p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25)) (res : s.regs.get? .x10 = some ptr) :
    BodyReplay base stop s [mark base 25] (beginLoop base ptr s) ∧ Kept s (beginLoop base ptr s) := by
  have a := move_register ready 25 pc (.Regidx 10) (.Regidx 21) ptr rfl res
  rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at a
  exact ⟨a,advance_kept (.refl s) _ _ _ rfl⟩

def nextLoop (base ptr lo : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 40) .x21 ptr
  let u := advanceData t (sitePC base 41) .x9 (lo+1)
  branchState u (sitePC base 26)

def nextTrace (base : Address) := [mark base 39,mark base 40,mark base 41]

theorem next_loop (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 39))
    (res : s.regs.get? .x10 = some ptr) (idx : s.regs.get? .x9 = some lo) :
    BodyReplay base stop s (nextTrace base) (nextLoop base ptr lo s) ∧
      Kept s (nextLoop base ptr lo s) := by
  let t := advanceData s (sitePC base 40) .x21 ptr
  let u := advanceData t (sitePC base 41) .x9 (lo+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [mark base 39] t := by
    have path := move_register (region _ (.refl s) rfl) 39 pc (.Regidx 10) (.Regidx 21) ptr rfl res
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at path
    exact path
  have b : BodyReplay base stop t [mark base 40] u := by
    have arg : t.regs.get? .x9 = some lo :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans idx
    have path := add_register_immediate (region _ kt rfl) 40 (read_put _ _ _) (.Regidx 9) (.Regidx 9)
      1 lo rfl arg
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at path
    exact path
  let v := put u .nextPC (fallPC base 41)
  have rv := region _ (kept_put ku .nextPC (fallPC base 41) rfl) rfl
  have here : v.regs.get? .PC = some (sitePC base 41) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 41 + (-42#21).signExtend 64 = sitePC base 26 := pc_add base 41 26 _ rfl
  have jump : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 41).scalar).run v =
      .ok (.Retire_Success ()) (put u .nextPC (sitePC base 26)) := by
    let imm : BitVec 21 := -42
    have dest : sitePC base 41 + sign_extend (m := 64) imm = sitePC base 26 := edge
    change (execute_JAL imm (.Regidx 0)).run v = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read v .nextPC (fallPC base 41) (read_put _ _ _),
      run_read v .PC _ here,dest,
      permit_jump v _ (site_even rv 26) rv.compressed]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put v .nextPC (sitePC base 26)) = _
    rw [show v = put u .nextPC (fallPC base 41) from rfl,put_replace]
  have d := retire_at (region _ ku rfl) 41 (read_put _ _ _) jump (read_put _ _ _)
  exact ⟨a.append (b.append d),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩

end Discv5.NodesSend.RISCV64
