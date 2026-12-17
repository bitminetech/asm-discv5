import Proofs.Discv5OnFindNodeRISCV64Member

namespace Discv5.OnFindNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.Bucket.RISCV64 (add_immediate put_replace)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_byte_result branchTaken)

def inactiveJump (v : BitVec 8) := (v == 0#8)
def inactiveTarget (v : BitVec 8) : SiteIndex := if inactiveJump v then 107 else 95

private theorem liveTest : ∀ v : BitVec 8, branchTaken .BEQ (v.zeroExtend 64) 0 = inactiveJump v := by
  decide +kernel

def inactiveTrace (base slot : Address) :=
  [observe (sitePC base 93) (siteAt 93) (slot+106#64),mark base 94]

def checkedLive (base : Address) (v : BitVec 8) (s : Machine) :=
  let t := advanceData s (sitePC base 94) .x5 (v.zeroExtend 64)
  branchState t (sitePC base (inactiveTarget v))

theorem inactive_run {p : Placement} {s : Machine} {base stop slot : Address} {v : BitVec 8}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 93))
    (arg : s.regs.get? .x23 = some slot)
    (grant : ByteRead p (put s .nextPC (fallPC base 93)) (slot+106#64))
    (word : mappedBytes (view p s) (slot+106#64) 1 = v) :
    BodyReplay base stop s (inactiveTrace base slot) (checkedLive base v s) ∧
      Kept s (checkedLive base v s) := by
  let t := advanceData s (sitePC base 94) .x5 (v.zeroExtend 64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 93) (siteAt 93) (slot+106#64)] t := by
    have addr : effectiveAddress s (siteAt 93) = slot+106#64 := by
      change (s.regs.get? .x23).getD 0 + 106#64 = _
      rw [arg]
      rfl
    have path := load_byte (region _ (.refl s) rfl) 93 pc (.Regidx 23) (.Regidx 5)
      106 slot rfl arg grant
    dsimp only at path
    rw [observed,addr,show (106 : BitVec 12).signExtend 64 = 106#64 from rfl,word,
      registerStep,fallPC,pc_add _ 93 94 _ rfl] at path
    exact path
  have h : t.regs.get? .x5 = some (v.zeroExtend 64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 94 + (44 : BitVec 13).signExtend 64 = sitePC base 107 :=
    pc_add base 94 107 _ rfl
  have fall : fallPC base 94 = sitePC base 95 := pc_add base 94 95 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 94) rfl) rfl
  have path := branch_register (region t kt rfl) 94 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 0) 44 .BEQ rfl (v.zeroExtend 64) 0 h rfl
    (by rw [edge]; exact site_even next 107)
  dsimp only at path
  rw [edge,fall,liveTest] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold checkedLive inactiveTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnFindNode.RISCV64
