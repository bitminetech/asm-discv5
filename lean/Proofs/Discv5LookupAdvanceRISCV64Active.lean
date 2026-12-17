import Proofs.Discv5LookupAdvanceRISCV64Gates

namespace Discv5.LookupAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def activeNext (flag : Address) : SiteIndex := if flag == 0#64 then 76 else 18

def activeTrace (base q : Address) :=
  [observe (sitePC base 16) (siteAt 16) (q+32),mark base 17]

def activeState (base flag : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 17) .x5 flag) (sitePC base (activeNext flag))

theorem active_run {p : Placement} {s : Machine} {base stop q flag : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 16))
    (arg : s.regs.get? .x9 = some q)
    (grant : WordRead p (put s .nextPC (fallPC base 16)) (q+32))
    (word : mappedBytes (view p s) (q+32#64) 8 = flag) :
    BodyReplay base stop s (activeTrace base q) (activeState base flag s) ∧
      Kept s (activeState base flag s) := by
  let t := advanceData s (sitePC base 17) .x5 flag
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 16) (siteAt 16) (q+32)] t := by
    have addr : effectiveAddress s (siteAt 16) = q+32 := by
      change (s.regs.get? .x9).getD 0 + 32#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 16 pc (.Regidx 9) (.Regidx 5) 32 q rfl arg grant
    dsimp only at path
    rw [observed,addr,show (32 : BitVec 12).signExtend 64 = 32#64 from rfl,word,
      registerStep,fallPC,pc_add _ 16 17 _ rfl] at path
    exact path
  have h : t.regs.get? .x5 = some flag := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 17 + (180 : BitVec 13).signExtend 64 = sitePC base 76 :=
    pc_add base 17 76 _ rfl
  have fall : fallPC base 17 = sitePC base 18 := pc_add base 17 18 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 17) rfl) rfl
  have path := branch_register (region t kt rfl) 17 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 0) 180 .BEQ rfl flag 0#64 h rfl (by rw [edge]; exact site_even next 76)
  dsimp only at path
  have pick : branchTaken .BEQ flag 0#64 = (flag == 0#64) := by simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold activeState activeNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.LookupAdvance.RISCV64
