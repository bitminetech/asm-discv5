import Proofs.Discv5RequestEndRISCV64Octet

namespace Discv5.RequestEnd.RISCV64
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
      .ok true (put s .nextPC (fallPC base i))) :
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
  exact retire_at entry i pc effect (read_put _ _ _)

theorem success_exit {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 31)) :
    BodyReplay base stop s [mark base 31] (branchState s (sitePC base 68)) := by
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 31) rfl) rfl
  exact jumpAt (region _ (.refl s) rfl) 31 68 pc 118 rfl rfl next.compressed

theorem removal_exit {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44)) :
    BodyReplay base stop s [mark base 44] (branchState s (sitePC base 68)) := by
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 44) rfl) rfl
  exact jumpAt (region _ (.refl s) rfl) 44 68 pc 76 rfl rfl next.compressed

def statusTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 32 else 28
def statusTrace (base : Address) := [mark base 27]
def statusState (base answer : Address) (s : Machine) := branchState s (sitePC base (statusTarget answer))

theorem status_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27))
    (arg : s.regs.get? .x18 = some answer) :
    BodyReplay base stop s (statusTrace base) (statusState base answer s) ∧ Kept s (statusState base answer s) := by
  have edge : sitePC base 27 + (16 : BitVec 13).signExtend 64 = sitePC base 32 :=
    pc_add base 27 32 _ rfl
  have fall : fallPC base 27 = sitePC base 28 := pc_add base 27 28 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 27) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 27 pc next.compressed
    (.Regidx 18) (.Regidx 0) 16 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 32)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold statusState statusTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.RequestEnd.RISCV64
