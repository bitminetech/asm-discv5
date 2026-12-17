import Proofs.Discv5RequestStartRISCV64Deadline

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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite word_regs)

def idTrace (base work root slot : Address) :=
  [observe (sitePC base 38) (siteAt 38) (work+8#64),
   observe (sitePC base 39) (siteAt 39) (root+176#64),mark base 40,
   observe (sitePC base 41) (siteAt 41) (root+176#64),
   observe (sitePC base 42) (siteAt 42) (slot+104#64)]

def nextId (base root prev : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 39) .x5 root
  let u := advanceData t (sitePC base 40) .x6 prev
  advanceData u (sitePC base 41) .x6 (prev+1)

def bumped (p : Placement) (base root prev : Address) (s : Machine) :=
  storedWord p base 41 (nextId base root prev s) (root+176#64) (prev+1)

def tagged (p : Placement) (base root slot prev : Address) (s : Machine) :=
  storedWord p base 42 (bumped p base root prev s) (slot+104#64) (prev+1)

theorem id_run {p : Placement} {s : Machine} {base stop work root slot prev : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38))
    (arg : s.regs.get? .x26 = some work) (dst : s.regs.get? .x21 = some slot)
    (grant : WordRead p (put s .nextPC (fallPC base 38)) (work+8#64))
    (state : mappedBytes (view p s) (work+8#64) 8 = root)
    (get : WordRead p (put (advanceData s (sitePC base 39) .x5 root) .nextPC (fallPC base 39)) (root+176#64))
    (counter : mappedBytes (view p s) (root+176#64) 8 = prev)
    (write : OrdinaryWordWrite (put (nextId base root prev s) .nextPC (fallPC base 41))
      (root+176#64) (p.physical (root+176#64)))
    (aligned : (root+176#64).toNat % 8 = 0)
    (image : Ready p (bumped p base root prev s) base stop)
    (copy : OrdinaryWordWrite (put (bumped p base root prev s) .nextPC (fallPC base 42))
      (slot+104#64) (p.physical (slot+104#64)))
    (align : (slot+104#64).toNat % 8 = 0) :
    BodyReplay base stop s (idTrace base work root slot) (tagged p base root slot prev s) := by
  let t := advanceData s (sitePC base 39) .x5 root
  let u := advanceData t (sitePC base 40) .x6 prev
  let v := nextId base root prev s
  let w := bumped p base root prev s
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 38) (siteAt 38) (work+8#64)] t := by
    have addr : effectiveAddress s (siteAt 38) = work+8#64 := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 38 pc (.Regidx 26) (.Regidx 5) 8 work rfl arg grant
    dsimp only at path
    rw [observed,addr,show (8 : BitVec 12).signExtend 64 = 8#64 from rfl,state,
      registerStep,fallPC,pc_add _ 38 39 _ rfl] at path
    exact path
  have origin : t.regs.get? .x5 = some root :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have b : BodyReplay base stop t [observe (sitePC base 39) (siteAt 39) (root+176#64)] u := by
    have addr : effectiveAddress t (siteAt 39) = root+176#64 := by
      change (t.regs.get? .x5).getD 0 + 176#64 = _
      rw [origin]
      rfl
    have data : mappedBytes (view p t) (root+176#64) 8 = prev := counter
    have path := load_dword (region t kt rfl) 39 (read_put _ _ _) (.Regidx 5) (.Regidx 6) 176 root rfl origin get
    dsimp only at path
    rw [observed,addr,show (176 : BitVec 12).signExtend 64 = 176#64 from rfl,data,
      registerStep,fallPC,pc_add _ 39 40 _ rfl] at path
    exact path
  have d : BodyReplay base stop u [mark base 40] v := by
    have src : u.regs.get? .x6 = some prev :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_register_immediate (region _ ku rfl) 40 (read_put _ _ _)
      (.Regidx 6) (.Regidx 6) 1 prev rfl src
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have src : v.regs.get? .x6 = some (prev+1) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ptr : v.regs.get? .x5 = some root := by
    unfold v nextId
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact origin
  have addr : effectiveAddress v (siteAt 41) = root+176#64 := by
    change (v.regs.get? .x5).getD 0 + 176#64 = _
    rw [ptr]
    rfl
  have e := store_dword (region v kv rfl) 41 (read_put _ _ _) (.Regidx 6) (.Regidx 5)
    176 root (prev+1) rfl ptr src write aligned
  dsimp only at e
  rw [observed,addr] at e
  have loc : w.regs.get? .x21 = some slot := by
    unfold w bumped storedWord
    rw [read_put_other _ _ _ _ (by decide),word_regs,read_put_other _ _ _ _ (by decide)]
    unfold nextId
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact dst
  have data : w.regs.get? .x6 = some (prev+1) := by
    unfold w bumped storedWord
    rw [read_put_other _ _ _ _ (by decide),word_regs,read_put_other _ _ _ _ (by decide)]
    exact src
  have dest : effectiveAddress w (siteAt 42) = slot+104#64 := by
    change (w.regs.get? .x21).getD 0 + 104#64 = _
    rw [loc]
    rfl
  have next : w.regs.get? .PC = some (sitePC base 42) :=
    (read_put _ _ _).trans (congrArg some (pc_add base 41 42 _ rfl))
  have f := store_dword (s := w) image 42 next (.Regidx 6) (.Regidx 21)
    104 slot (prev+1) rfl loc data copy align
  dsimp only at f
  rw [observed,dest] at f
  exact a.append (b.append (d.append (e.append f)))

end Discv5.RequestStart.RISCV64
