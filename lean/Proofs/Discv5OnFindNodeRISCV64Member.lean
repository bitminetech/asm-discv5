import Proofs.Discv5OnFindNodeRISCV64Range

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

def markerJump (v : BitVec 8) := !(v == 1#8)
def markerTarget (v : BitVec 8) : SiteIndex := if markerJump v then 107 else 93

private theorem byteTest : ∀ v : BitVec 8, branchTaken .BNE (v.zeroExtend 64) 1 = markerJump v := by
  decide +kernel

def markerTrace (base slot : Address) :=
  [observe (sitePC base 90) (siteAt 90) (slot+104#64),mark base 91,mark base 92]

def marked (base : Address) (v : BitVec 8) (s : Machine) :=
  let t := advanceData s (sitePC base 91) .x5 (v.zeroExtend 64)
  branchState (advanceData t (sitePC base 92) .x17 1) (sitePC base (markerTarget v))

theorem marker_run {p : Placement} {s : Machine} {base stop slot : Address} {v : BitVec 8}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 90))
    (arg : s.regs.get? .x23 = some slot)
    (grant : ByteRead p (put s .nextPC (fallPC base 90)) (slot+104#64))
    (word : mappedBytes (view p s) (slot+104#64) 1 = v) :
    BodyReplay base stop s (markerTrace base slot) (marked base v s) ∧
      Kept s (marked base v s) := by
  let t := advanceData s (sitePC base 91) .x5 (v.zeroExtend 64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 90) (siteAt 90) (slot+104#64)] t := by
    have addr : effectiveAddress s (siteAt 90) = slot+104#64 := by
      change (s.regs.get? .x23).getD 0 + 104#64 = _
      rw [arg]
      rfl
    have path := load_byte (region _ (.refl s) rfl) 90 pc (.Regidx 23) (.Regidx 5)
      104 slot rfl arg grant
    dsimp only at path
    rw [observed,addr,show (104 : BitVec 12).signExtend 64 = 104#64 from rfl,word,
      registerStep,fallPC,pc_add _ 90 91 _ rfl] at path
    exact path
  have h : t.regs.get? .x5 = some (v.zeroExtend 64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  let u := advanceData t (sitePC base 92) .x17 1
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have d : BodyReplay base stop t [mark base 91] u := by
    have run := add_register_immediate (region _ kt rfl) 91 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 91 92 _ rfl] at run
    exact run
  have left : u.regs.get? .x5 = some (v.zeroExtend 64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h
  have right : u.regs.get? .x17 = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 92 + (52 : BitVec 13).signExtend 64 = sitePC base 107 :=
    pc_add base 92 107 _ rfl
  have fall : fallPC base 92 = sitePC base 93 := pc_add base 92 93 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 92) rfl) rfl
  have path := branch_register (region u ku rfl) 92 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 52 .BNE rfl (v.zeroExtend 64) 1 left right
    (by rw [edge]; exact site_even next 107)
  dsimp only at path
  rw [edge,fall,byteTest] at path
  refine ⟨a.append (d.append ?_),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold marked markerTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnFindNode.RISCV64
