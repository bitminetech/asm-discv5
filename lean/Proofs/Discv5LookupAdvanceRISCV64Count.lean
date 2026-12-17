import Proofs.Discv5LookupAdvanceRISCV64Index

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

def countNext (pos bound : Address) : SiteIndex :=
  if decide (bound.toNat ≤ pos.toNat) then 39 else 29

def countTrace (base q : Address) :=
  [observe (sitePC base 27) (siteAt 27) (q+48),mark base 28]

def countState (base pos bound : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 28) .x5 bound) (sitePC base (countNext pos bound))

theorem count_run {p : Placement} {s : Machine} {base stop q pos bound : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27))
    (arg : s.regs.get? .x9 = some q)
    (index : s.regs.get? .x19 = some pos)
    (grant : WordRead p (put s .nextPC (fallPC base 27)) (q+48))
    (word : mappedBytes (view p s) (q+48#64) 8 = bound) :
    BodyReplay base stop s (countTrace base q) (countState base pos bound s) ∧
      Kept s (countState base pos bound s) := by
  let t := advanceData s (sitePC base 28) .x5 bound
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 27) (siteAt 27) (q+48)] t := by
    have addr : effectiveAddress s (siteAt 27) = q+48 := by
      change (s.regs.get? .x9).getD 0 + 48#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 27 pc (.Regidx 9) (.Regidx 5) 48 q rfl arg grant
    dsimp only at path
    rw [observed,addr,show (48 : BitVec 12).signExtend 64 = 48#64 from rfl,word,
      registerStep,fallPC,pc_add _ 27 28 _ rfl] at path
    exact path
  have h : t.regs.get? .x5 = some bound := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have idx : t.regs.get? .x19 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans index
  have edge : sitePC base 28 + (34 : BitVec 13).signExtend 64 = sitePC base 39 :=
    pc_add base 28 39 _ rfl
  have fall : fallPC base 28 = sitePC base 29 := pc_add base 28 29 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 28) rfl) rfl
  have path := branch_register (region t kt rfl) 28 (read_put _ _ _) next.compressed
    (.Regidx 19) (.Regidx 5) 34 .BGEU rfl pos bound idx h (by rw [edge]; exact site_even next 39)
  dsimp only at path
  have pick : branchTaken .BGEU pos bound = decide (bound.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold countState countNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def askNext (pos bound : Address) : SiteIndex :=
  if decide (bound.toNat ≤ pos.toNat) then 69 else 43

def askTrace (base q : Address) :=
  [observe (sitePC base 41) (siteAt 41) (q+48),mark base 42]

def askState (base pos bound : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 42) .x5 bound) (sitePC base (askNext pos bound))

theorem ask_run {p : Placement} {s : Machine} {base stop q pos bound : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 41))
    (arg : s.regs.get? .x9 = some q)
    (index : s.regs.get? .x19 = some pos)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) (q+48))
    (word : mappedBytes (view p s) (q+48#64) 8 = bound) :
    BodyReplay base stop s (askTrace base q) (askState base pos bound s) ∧
      Kept s (askState base pos bound s) := by
  let t := advanceData s (sitePC base 42) .x5 bound
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 41) (siteAt 41) (q+48)] t := by
    have addr : effectiveAddress s (siteAt 41) = q+48 := by
      change (s.regs.get? .x9).getD 0 + 48#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 41 pc (.Regidx 9) (.Regidx 5) 48 q rfl arg grant
    dsimp only at path
    rw [observed,addr,show (48 : BitVec 12).signExtend 64 = 48#64 from rfl,word,
      registerStep,fallPC,pc_add _ 41 42 _ rfl] at path
    exact path
  have h : t.regs.get? .x5 = some bound := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have idx : t.regs.get? .x19 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans index
  have edge : sitePC base 42 + (78 : BitVec 13).signExtend 64 = sitePC base 69 :=
    pc_add base 42 69 _ rfl
  have fall : fallPC base 42 = sitePC base 43 := pc_add base 42 43 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 42) rfl) rfl
  have path := branch_register (region t kt rfl) 42 (read_put _ _ _) next.compressed
    (.Regidx 19) (.Regidx 5) 78 .BGEU rfl pos bound idx h (by rw [edge]; exact site_even next 69)
  dsimp only at path
  have pick : branchTaken .BGEU pos bound = decide (bound.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold askState askNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.LookupAdvance.RISCV64
