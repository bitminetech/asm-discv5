import Proofs.Discv5LookupAdvanceRISCV64Active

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

def table (base root : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 19) .x5 root
  let u := advanceData t (sitePC base 20) .x17 237568
  let v := advanceData u (sitePC base 21) .x17 238000
  let w := advanceData v (sitePC base 22) .x5 (root+238000)
  w

def tableTrace (base work : Address) : List Access :=
  [observe (sitePC base 18) (siteAt 18) (work+8#64),
    mark base 19,mark base 20,mark base 21]

variable {p : Placement} {s : Machine} {base stop work root : Address}

theorem table_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 18))
    (arg : s.regs.get? .x26 = some work)
    (grant : WordRead p (put s .nextPC (fallPC base 18)) (work+8#64))
    (word : mappedBytes (view p s) (work+8#64) 8 = root) :
    BodyReplay base stop s (tableTrace base work) (table base root s) ∧
      Kept s (table base root s) := by
  let t := advanceData s (sitePC base 19) .x5 root
  let u := advanceData t (sitePC base 20) .x17 237568
  let v := advanceData u (sitePC base 21) .x17 238000
  let w := advanceData v (sitePC base 22) .x5 (root+238000)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 18) (siteAt 18) (work+8#64)] t := by
    have addr : effectiveAddress s (siteAt 18) = work+8 := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 18 pc (.Regidx 26) (.Regidx 5)
      8 work rfl arg grant
    dsimp only at path
    rw [observed,addr,show (8 : BitVec 12).signExtend 64 = 8#64 from rfl,word,
      registerStep,fallPC,pc_add _ 18 19 _ rfl] at path
    exact path
  have b : BodyReplay base stop t [mark base 19] u := by
    have effect : (executeScalar (siteAt 19).scalar).run
        (put t .nextPC (fallPC base 19)) =
        .ok (.Retire_Success ()) (put (put t .nextPC (fallPC base 19)) .x17 237568) := rfl
    have path := retire_at (region _ kt rfl) 19 (read_put _ _ _) effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold fallPC at path
    rw [pc_add _ 19 20 _ rfl] at path
    exact path
  have d : BodyReplay base stop u [mark base 20] v := by
    have src : u.regs.get? .x17 = some 237568 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_register_immediate (region _ ku rfl) 20 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 432 237568 rfl src
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at path
    exact path
  have e : BodyReplay base stop v [mark base 21] w := by
    have left : v.regs.get? .x5 = some root := by
      unfold v u
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : v.regs.get? .x17 = some 238000 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_registers (region _ kv rfl) 21 (read_put _ _ _) (.Regidx 17) (.Regidx 5)
      (.Regidx 5) root 238000 rfl left right
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at path
    exact path
  exact ⟨a.append (b.append (d.append e)),kw⟩

end Discv5.LookupAdvance.RISCV64
