import Proofs.Discv5OnNodesRISCV64Scale
namespace Discv5.OnNodes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def forLookupJump (v : Address) := !(v == 1#64)
def forLookupTarget (v : Address) : SiteIndex := if forLookupJump v then 58 else 47
def forLookupTrace (base : Address) : List Access := [mark base 45,mark base 46]

private theorem forLookupTest : ∀ v : Address, branchTaken .BNE v 1 = forLookupJump v := by
  intro v
  rfl

def forLookupState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 46) .x17 1) (sitePC base (forLookupTarget v))

theorem forLookup_run {p : Placement} {s : Machine} {base stop : Address} {v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45)) (arg : s.regs.get? .x5 = some v) :
    BodyReplay base stop s (forLookupTrace base) (forLookupState base v s) ∧ Kept s (forLookupState base v s) := by
  let u := advanceData s (sitePC base 46) .x17 1
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 45] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 45 pc
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at run
    exact run
  have left : u.regs.get? .x5 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 46 + (42 : BitVec 13).signExtend 64 = sitePC base 58 :=
    pc_add base 46 58 _ rfl
  have fall : fallPC base 46 = sitePC base 47 := pc_add base 46 47 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 46) rfl) rfl
  have path := branch_register (region u ku rfl) 46 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 42 .BNE rfl v 1 left right
    (by rw [edge]; exact site_even next 58)
  dsimp only at path
  rw [edge,fall,forLookupTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold forLookupState forLookupTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def inactiveTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 58 else 57
def inactiveTrace (base : Address) := [mark base 56]
def inactiveState (base answer : Address) (s : Machine) := branchState s (sitePC base (inactiveTarget answer))

theorem inactive_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 56))
    (arg : s.regs.get? .x6 = some answer) :
    BodyReplay base stop s (inactiveTrace base) (inactiveState base answer s) ∧ Kept s (inactiveState base answer s) := by
  have edge : sitePC base 56 + ((6) : BitVec 13).signExtend 64 = sitePC base 58 :=
    pc_add base 56 58 _ rfl
  have fall : fallPC base 56 = sitePC base 57 := pc_add base 56 57 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 56) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 56 pc next.compressed
    (.Regidx 6) (.Regidx 0) (6) .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 58)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold inactiveState inactiveTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def itemsNext (pos endAt : Address) : SiteIndex :=
  if decide (endAt.toNat ≤ pos.toNat) then 94 else 69

def itemsState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (itemsNext pos endAt))

def itemsTrace (base : Address) := [mark base 68]

theorem items_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 68)) (count : s.regs.get? .x18 = some pos) (bound : s.regs.get? .x19 = some endAt) :
    BodyReplay base stop s (itemsTrace base) (itemsState base pos endAt s) ∧
      Kept s (itemsState base pos endAt s) := by
  have edge : sitePC base 68 + ((60) : BitVec 13).signExtend 64 = sitePC base 94 :=
    pc_add base 68 94 _ rfl
  have fall : fallPC base 68 = sitePC base 69 := pc_add base 68 69 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 68) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 68 pc next.compressed
    (.Regidx 18) (.Regidx 19) (60) .BGEU rfl pos endAt count bound (by rw [edge]; exact site_even next 94)
  dsimp only at path
  have pick : branchTaken .BGEU pos endAt = decide (endAt.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold itemsState itemsNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def knownTotalTarget (answer : Address) : SiteIndex := if (!(answer == 0#64)) then 102 else 96
def knownTotalTrace (base : Address) := [mark base 95]
def knownTotalState (base answer : Address) (s : Machine) := branchState s (sitePC base (knownTotalTarget answer))

theorem knownTotal_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 95))
    (arg : s.regs.get? .x5 = some answer) :
    BodyReplay base stop s (knownTotalTrace base) (knownTotalState base answer s) ∧ Kept s (knownTotalState base answer s) := by
  have edge : sitePC base 95 + ((22) : BitVec 13).signExtend 64 = sitePC base 102 :=
    pc_add base 95 102 _ rfl
  have fall : fallPC base 95 = sitePC base 96 := pc_add base 95 96 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 95) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 95 pc next.compressed
    (.Regidx 5) (.Regidx 0) (22) .BNE rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 102)
  dsimp only at path
  have pick : branchTaken .BNE answer 0#64 = (!(answer == 0#64)) := by
    simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold knownTotalState knownTotalTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def atCapNext (pos endAt : Address) : SiteIndex :=
  if decide (endAt.toNat ≤ pos.toNat) then 99 else 98

def atCapState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (atCapNext pos endAt))

def atCapTrace (base : Address) := [mark base 97]

theorem atCap_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 97)) (count : s.regs.get? .x23 = some pos) (bound : s.regs.get? .x5 = some endAt) :
    BodyReplay base stop s (atCapTrace base) (atCapState base pos endAt s) ∧
      Kept s (atCapState base pos endAt s) := by
  have edge : sitePC base 97 + ((6) : BitVec 13).signExtend 64 = sitePC base 99 :=
    pc_add base 97 99 _ rfl
  have fall : fallPC base 97 = sitePC base 98 := pc_add base 97 98 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 97) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 97 pc next.compressed
    (.Regidx 23) (.Regidx 5) (6) .BGEU rfl pos endAt count bound (by rw [edge]; exact site_even next 99)
  dsimp only at path
  have pick : branchTaken .BGEU pos endAt = decide (endAt.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold atCapState atCapNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def positiveTarget (answer : Address) : SiteIndex := if (!(answer == 0#64)) then 101 else 100
def positiveTrace (base : Address) := [mark base 99]
def positiveState (base answer : Address) (s : Machine) := branchState s (sitePC base (positiveTarget answer))

theorem positive_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 99))
    (arg : s.regs.get? .x5 = some answer) :
    BodyReplay base stop s (positiveTrace base) (positiveState base answer s) ∧ Kept s (positiveState base answer s) := by
  have edge : sitePC base 99 + ((6) : BitVec 13).signExtend 64 = sitePC base 101 :=
    pc_add base 99 101 _ rfl
  have fall : fallPC base 99 = sitePC base 100 := pc_add base 99 100 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 99) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 99 pc next.compressed
    (.Regidx 5) (.Regidx 0) (6) .BNE rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 101)
  dsimp only at path
  have pick : branchTaken .BNE answer 0#64 = (!(answer == 0#64)) := by
    simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold positiveState positiveTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def needMoreNext (pos endAt : Address) : SiteIndex :=
  if decide (pos.toNat < endAt.toNat) then 111 else 106

def needMoreState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (needMoreNext pos endAt))

def needMoreTrace (base : Address) := [mark base 105]

theorem needMore_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 105)) (count : s.regs.get? .x6 = some pos) (bound : s.regs.get? .x5 = some endAt) :
    BodyReplay base stop s (needMoreTrace base) (needMoreState base pos endAt s) ∧
      Kept s (needMoreState base pos endAt s) := by
  have edge : sitePC base 105 + ((16) : BitVec 13).signExtend 64 = sitePC base 111 :=
    pc_add base 105 111 _ rfl
  have fall : fallPC base 105 = sitePC base 106 := pc_add base 105 106 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 105) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 105 pc next.compressed
    (.Regidx 6) (.Regidx 5) (16) .BLTU rfl pos endAt count bound (by rw [edge]; exact site_even next 111)
  dsimp only at path
  have pick : branchTaken .BLTU pos endAt = decide (pos.toNat < endAt.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold needMoreState needMoreNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnNodes.RISCV64
