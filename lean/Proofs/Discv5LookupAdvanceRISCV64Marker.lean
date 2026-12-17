import Proofs.Discv5LookupAdvanceRISCV64Locate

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


def pendingNext (flag : Address) : SiteIndex := if !(flag == 1#64) then 37 else 36

def pendingTrace (base q : Address) :=
  [observe (sitePC base 33) (siteAt 33) (q+104),mark base 34,mark base 35]

def pendingState (base flag : Address) (s : Machine) :=
  branchState (advanceData (advanceData s (sitePC base 34) .x6 flag) (sitePC base 35) .x17 1) (sitePC base (pendingNext flag))

theorem pending_run {p : Placement} {s : Machine} {base stop q flag : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg : s.regs.get? .x20 = some q)
    (grant : WordRead p (put s .nextPC (fallPC base 33)) (q+104))
    (word : mappedBytes (view p s) (q+104#64) 8 = flag) :
    BodyReplay base stop s (pendingTrace base q) (pendingState base flag s) ∧
      Kept s (pendingState base flag s) := by
  let t := advanceData s (sitePC base 34) .x6 flag
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 33) (siteAt 33) (q+104)] t := by
    have addr : effectiveAddress s (siteAt 33) = q+104 := by
      change (s.regs.get? .x20).getD 0 + 104#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 33 pc (.Regidx 20) (.Regidx 6) 104 q rfl arg grant
    dsimp only at path
    rw [observed,addr,show (104 : BitVec 12).signExtend 64 = 104#64 from rfl,word,
      registerStep,fallPC,pc_add _ 33 34 _ rfl] at path
    exact path
  have h : t.regs.get? .x6 = some flag := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  let u := advanceData t (sitePC base 35) .x17 1
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have b : BodyReplay base stop t [mark base 34] u := by
    have run := add_register_immediate (region _ kt rfl) 34 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have x : u.regs.get? .x6 = some flag :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h
  have y : u.regs.get? .x17 = some 1#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 35 + (6 : BitVec 13).signExtend 64 = sitePC base 37 :=
    pc_add base 35 37 _ rfl
  have fall : fallPC base 35 = sitePC base 36 := pc_add base 35 36 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 35) rfl) rfl
  have path := branch_register (region u ku rfl) 35 (read_put _ _ _) next.compressed
    (.Regidx 6) (.Regidx 17) 6 .BNE rfl flag 1#64 x y (by rw [edge]; exact site_even next 37)
  dsimp only at path
  have pick : branchTaken .BNE flag 1#64 = (!(flag == 1#64)) := by simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨a.append (b.append ?_),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold pendingState pendingNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def nonzeroNext (flag : Address) : SiteIndex := if !(flag == 0#64) then 67 else 49

def nonzeroTrace (base q : Address) :=
  [observe (sitePC base 47) (siteAt 47) (q+104),mark base 48]

def nonzeroState (base flag : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 48) .x6 flag) (sitePC base (nonzeroNext flag))

theorem nonzero_run {p : Placement} {s : Machine} {base stop q flag : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 47))
    (arg : s.regs.get? .x20 = some q)
    (grant : WordRead p (put s .nextPC (fallPC base 47)) (q+104))
    (word : mappedBytes (view p s) (q+104#64) 8 = flag) :
    BodyReplay base stop s (nonzeroTrace base q) (nonzeroState base flag s) ∧
      Kept s (nonzeroState base flag s) := by
  let t := advanceData s (sitePC base 48) .x6 flag
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 47) (siteAt 47) (q+104)] t := by
    have addr : effectiveAddress s (siteAt 47) = q+104 := by
      change (s.regs.get? .x20).getD 0 + 104#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 47 pc (.Regidx 20) (.Regidx 6) 104 q rfl arg grant
    dsimp only at path
    rw [observed,addr,show (104 : BitVec 12).signExtend 64 = 104#64 from rfl,word,
      registerStep,fallPC,pc_add _ 47 48 _ rfl] at path
    exact path
  have h : t.regs.get? .x6 = some flag := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 48 + (52 : BitVec 13).signExtend 64 = sitePC base 67 :=
    pc_add base 48 67 _ rfl
  have fall : fallPC base 48 = sitePC base 49 := pc_add base 48 49 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 48) rfl) rfl
  have path := branch_register (region t kt rfl) 48 (read_put _ _ _) next.compressed
    (.Regidx 6) (.Regidx 0) 52 .BNE rfl flag 0#64 h rfl (by rw [edge]; exact site_even next 67)
  dsimp only at path
  have pick : branchTaken .BNE flag 0#64 = (!(flag == 0#64)) := by simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold nonzeroState nonzeroNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.LookupAdvance.RISCV64
