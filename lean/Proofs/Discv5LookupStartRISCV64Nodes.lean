import Proofs.Discv5LookupStartRISCV64Activate

namespace Discv5.LookupStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def nodes (base root : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 41) .x5 root
  let u := advanceData t (sitePC base 42) .x17 4096
  let v := advanceData u (sitePC base 43) .x17 2096
  let w := advanceData v (sitePC base 44) .x20 (root+2096)
  advanceData w (sitePC base 45) .x21 442

def nodesTrace (base work : Address) : List Access :=
  [observe (sitePC base 40) (siteAt 40) (work+8#64),
    mark base 41,mark base 42,mark base 43,mark base 44]

variable {p : Placement} {s : Machine} {base stop work root : Address}

theorem nodes_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 40))
    (arg : s.regs.get? .x26 = some work)
    (grant : WordRead p (put s .nextPC (fallPC base 40)) (work+8#64))
    (word : mappedBytes (view p s) (work+8#64) 8 = root) :
    BodyReplay base stop s (nodesTrace base work) (nodes base root s) ∧
      Kept s (nodes base root s) := by
  let t := advanceData s (sitePC base 41) .x5 root
  let u := advanceData t (sitePC base 42) .x17 4096
  let v := advanceData u (sitePC base 43) .x17 2096
  let w := advanceData v (sitePC base 44) .x20 (root+2096)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 40) (siteAt 40) (work+8#64)] t := by
    have addr : effectiveAddress s (siteAt 40) = work+8 := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 40 pc (.Regidx 26) (.Regidx 5)
      8 work rfl arg grant
    dsimp only at path
    rw [observed,addr,show (8 : BitVec 12).signExtend 64 = 8#64 from rfl,word,
      registerStep,fallPC,pc_add _ 40 41 _ rfl] at path
    exact path
  have b : BodyReplay base stop t [mark base 41] u := by
    have effect : (executeScalar (siteAt 41).scalar).run
        (put t .nextPC (fallPC base 41)) =
        .ok (.Retire_Success ()) (put (put t .nextPC (fallPC base 41)) .x17 4096) := rfl
    have path := retire_at (region _ kt rfl) 41 (read_put _ _ _) effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold fallPC at path
    rw [pc_add _ 41 42 _ rfl] at path
    exact path
  have d : BodyReplay base stop u [mark base 42] v := by
    have src : u.regs.get? .x17 = some 4096 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_register_immediate (region _ ku rfl) 42 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 2096 4096 rfl src
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at path
    exact path
  have e : BodyReplay base stop v [mark base 43] w := by
    have left : v.regs.get? .x5 = some root := by
      unfold v u
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : v.regs.get? .x17 = some 2096 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_registers (region _ kv rfl) 43 (read_put _ _ _) (.Regidx 17) (.Regidx 5)
      (.Regidx 20) root 2096 rfl left right
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at path
    exact path
  have f : BodyReplay base stop w [mark base 44] (nodes base root s) := by
    have path := add_register_immediate (region _ kw rfl) 44 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) 442 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 44 45 _ rfl] at path
    exact path
  exact ⟨a.append (b.append (d.append (e.append f))),advance_kept kw _ _ _ rfl⟩

end Discv5.LookupStart.RISCV64
