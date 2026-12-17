import Proofs.Discv5RequestEndRISCV64Reads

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

open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR assignGPR_nextPC assignGPR_run)

def checkPeerJump (v : BitVec 8) := !(v == 2#8)
def checkPeerTarget (v : BitVec 8) : SiteIndex := if checkPeerJump v then 45 else 21
def checkPeerTrace (base : Address) : List Access := [mark base 19,mark base 20]

private theorem checkPeerTest : ∀ v : BitVec 8, branchTaken .BNE (v.zeroExtend 64) 2 = checkPeerJump v := by
  decide +kernel

def checkPeerState (base : Address) (v : BitVec 8) (s : Machine) :=
  branchState (advanceData s (sitePC base 20) .x17 2) (sitePC base (checkPeerTarget v))

theorem checkPeer_run {p : Placement} {s : Machine} {base stop : Address} {v : BitVec 8}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 19)) (arg : s.regs.get? .x19 = some (v.zeroExtend 64)) :
    BodyReplay base stop s (checkPeerTrace base) (checkPeerState base v s) ∧ Kept s (checkPeerState base v s) := by
  let u := advanceData s (sitePC base 20) .x17 2
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 19] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 19 pc
      (.Regidx 0) (.Regidx 17) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 19 20 _ rfl] at run
    exact run
  have left : u.regs.get? .x19 = some (v.zeroExtend 64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 2 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 20 + (78 : BitVec 13).signExtend 64 = sitePC base 45 :=
    pc_add base 20 45 _ rfl
  have fall : fallPC base 20 = sitePC base 21 := pc_add base 20 21 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 20) rfl) rfl
  have path := branch_register (region u ku rfl) 20 (read_put _ _ _) next.compressed
    (.Regidx 19) (.Regidx 17) 78 .BNE rfl (v.zeroExtend 64) 2 left right
    (by rw [edge]; exact site_even next 45)
  dsimp only at path
  rw [edge,fall,checkPeerTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold checkPeerState checkPeerTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def lookupJump (v : BitVec 8) := !(v == 1#8)
def lookupTarget (v : BitVec 8) : SiteIndex := if lookupJump v then 68 else 47
def lookupTrace (base : Address) : List Access := [mark base 45,mark base 46]

private theorem lookupTest : ∀ v : BitVec 8, branchTaken .BNE (v.zeroExtend 64) 1 = lookupJump v := by
  decide +kernel

def lookupState (base : Address) (v : BitVec 8) (s : Machine) :=
  branchState (advanceData s (sitePC base 46) .x17 1) (sitePC base (lookupTarget v))

theorem lookup_run {p : Placement} {s : Machine} {base stop : Address} {v : BitVec 8}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45)) (arg : s.regs.get? .x19 = some (v.zeroExtend 64)) :
    BodyReplay base stop s (lookupTrace base) (lookupState base v s) ∧ Kept s (lookupState base v s) := by
  let u := advanceData s (sitePC base 46) .x17 1
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 45] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 45 pc
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at run
    exact run
  have left : u.regs.get? .x19 = some (v.zeroExtend 64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 46 + (72 : BitVec 13).signExtend 64 = sitePC base 68 :=
    pc_add base 46 68 _ rfl
  have fall : fallPC base 46 = sitePC base 47 := pc_add base 46 47 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 46) rfl) rfl
  have path := branch_register (region u ku rfl) 46 (read_put _ _ _) next.compressed
    (.Regidx 19) (.Regidx 17) 72 .BNE rfl (v.zeroExtend 64) 1 left right
    (by rw [edge]; exact site_even next 68)
  dsimp only at path
  rw [edge,fall,lookupTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold lookupState lookupTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.RequestEnd.RISCV64
