import Proofs.Discv5RequestStartRISCV64Marker

namespace Discv5.RequestStart.RISCV64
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

def fullTrace (base : Address) := [mark base 29,mark base 30]
def full (base : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 30) .x10 0) (sitePC base 69)
def found (base slot : Address) (s : Machine) := advanceData s (sitePC base 69) .x10 slot

variable {p : Placement} {s : Machine} {base stop slot : Address}

theorem full_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29)) :
    BodyReplay base stop s (fullTrace base) (full base s) ∧ Kept s (full base s) := by
  let t := advanceData s (sitePC base 30) .x10 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 29] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 29 pc (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  let ready := put t .nextPC (fallPC base 30)
  have zca := (region ready (kept_put kt .nextPC _ rfl) rfl).compressed
  have pc' : ready.regs.get? .PC = some (sitePC base 30) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have dest : sitePC base 30 + (130 : BitVec 21).signExtend 64 = sitePC base 69 :=
    pc_add base 30 69 _ rfl
  have grant := permit_jump ready (sitePC base 69) (site_even (region ready (kept_put kt .nextPC _ rfl) rfl) 69) zca
  have jump : (jump_to (sitePC base 30 + sign_extend (m := 64) (130 : BitVec 21))).run ready =
      .ok (.Retire_Success ()) (put t .nextPC (sitePC base 69)) := by
    change (jump_to (sitePC base 30 + (130 : BitVec 21).signExtend 64)).run ready = _
    rw [dest,grant]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace t .nextPC (fallPC base 30) _)
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 30).scalar).run ready =
      .ok (.Retire_Success ()) (put t .nextPC (sitePC base 69)) := by
    change (execute_JAL 130 (.Regidx 0)).run ready = _
    have next : ready.regs.get? .nextPC = some (fallPC base 30) := read_put _ _ _
    simp only [execute_JAL,get_next_pc,run_bind,run_pure,run_read ready .PC _ pc',
      run_read ready .nextPC _ next,jump]
    rfl
  have b := retire_at (region t kt rfl) 30 (read_put _ _ _) effect (read_put _ _ _)
  exact ⟨a.append b,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩

theorem found_run (entry : Ready p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 68)) (arg : s.regs.get? .x21 = some slot) :
    BodyReplay base stop s [mark base 68] (found base slot s) ∧ Kept s (found base slot s) := by
  have run := move_register entry 68 pc (.Regidx 21) (.Regidx 10) slot rfl arg
  rw [registerStep,fallPC,pc_add _ 68 69 _ rfl] at run
  exact ⟨run,advance_kept (.refl s) _ _ _ rfl⟩

end Discv5.RequestStart.RISCV64
