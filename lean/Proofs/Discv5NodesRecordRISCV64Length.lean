import Proofs.Discv5NodesRecordRISCV64Skip
import Proofs.Discv5NodesRecordRISCV64Width

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def lengthTarget (n : Address) : SiteIndex := if 55 < n.toNat then 25 else 29

def lengthTrace (base item : Address) : List Access :=
  [observe (sitePC base 21) (siteAt 21) (item+16#64), mark base 22, mark base 23, mark base 24]

def initialized (s : Machine) (base n : Address) :=
  let a := advanceData s (sitePC base 22) .x7 n
  let b := advanceData a (sitePC base 23) .x21 1#64
  advanceData b (sitePC base 24) .x17 55#64

def tested (s : Machine) (base n : Address) :=
  branchState (initialized s base n) (sitePC base (lengthTarget n))

theorem length_run {p : Placement} {s : Machine} {base stop item n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (item+16#64))
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (arg : s.regs.get? .x9 = some item)
    (data : mappedBytes (view p s) (item+16#64) 8 = n) :
    BodyReplay base stop s (lengthTrace base item) (tested s base n) ∧
    Kept s (tested s base n) ∧
    (tested s base n).regs.get? .PC = some (sitePC base (lengthTarget n)) := by
  let a := advanceData s (sitePC base 22) .x7 n
  let b := advanceData a (sitePC base 23) .x21 1#64
  let c := advanceData b (sitePC base 24) .x17 55#64
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have r21 : BodyReplay base stop s [observe (sitePC base 21) (siteAt 21) (item+16#64)] a := by
    have ram := read _ (kept_put (.refl s) .nextPC (fallPC base 21) rfl) rfl
    have run := load_dword (region s (.refl s) rfl) 21 pc (.Regidx 9) (.Regidx 7) 16 item rfl arg ram
    have load : mappedBytes (view p s) (item+(16 : BitVec 12).signExtend 64) 8 = n := data
    have addr : effectiveAddress s (siteAt 21) = item+16#64 := by
      change (s.regs.get? .x9).getD 0 + (16 : BitVec 12).signExtend 64 = _
      rw [arg]; rfl
    dsimp only at run
    rw [observed,addr,load,registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  have r22 : BodyReplay base stop a [mark base 22] b := by
    have run := add_register_immediate (region a ka rfl) 22 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have r23 : BodyReplay base stop b [mark base 23] c := by
    have run := add_register_immediate (region b kb rfl) 23 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 55 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have r24 : BodyReplay base stop c [mark base 24] (tested s base n) := by
    have left : c.regs.get? .x17 = some 55#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : c.regs.get? .x7 = some n := by
      unfold c b a advanceData
      rw [read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put]
    have edge : sitePC base 24 + (16 : BitVec 13).signExtend 64 = sitePC base 29 :=
      pc_add base 24 29 _ rfl
    have fall : fallPC base 24 = sitePC base 25 := pc_add base 24 25 _ rfl
    have next := region _ (kept_put kc .nextPC (fallPC base 24) rfl) rfl
    have run := branch_register (region c kc rfl) 24 (read_put _ _ _) next.compressed
      (.Regidx 17) (.Regidx 7) 16 .BGEU rfl 55#64 n left right
      (by rw [edge]; exact site_even next 29)
    have test : branchTaken .BGEU 55#64 n = decide (n.toNat ≤ 55) := by
      apply Bool.eq_iff_iff.mpr
      simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
      omega
    dsimp only at run
    rw [test,edge,fall] at run
    unfold tested lengthTarget
    by_cases high : 55 < n.toNat
    · rw [if_pos high]
      rw [if_neg (by simp; omega)] at run
      exact run
    · rw [if_neg high]
      rw [if_pos (decide_eq_true (by omega))] at run
      exact run
  exact ⟨r21.append (r22.append (r23.append r24)),
    kept_put (kept_put kc .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

end Discv5.NodesRecord.RISCV64
