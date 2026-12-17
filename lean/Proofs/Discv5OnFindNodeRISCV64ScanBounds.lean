import Proofs.Discv5OnFindNodeRISCV64Index
import Proofs.Discv5OnFindNodeRISCV64Gates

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

def itemsNext (pos endAt : Address) : SiteIndex :=
  if decide (endAt.toNat ≤ pos.toNat) then 62 else 34

def itemsState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (itemsNext pos endAt))

def itemsTrace (base : Address) := [mark base 33]

theorem items_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33)) (count : s.regs.get? .x18 = some pos) (bound : s.regs.get? .x19 = some endAt) :
    BodyReplay base stop s (itemsTrace base) (itemsState base pos endAt s) ∧
      Kept s (itemsState base pos endAt s) := by
  have edge : sitePC base 33 + ((90) : BitVec 13).signExtend 64 = sitePC base 62 :=
    pc_add base 33 62 _ rfl
  have fall : fallPC base 33 = sitePC base 34 := pc_add base 33 34 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 33) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 33 pc next.compressed
    (.Regidx 18) (.Regidx 19) (90) .BGEU rfl pos endAt count bound (by rw [edge]; exact site_even next 62)
  dsimp only at path
  have pick : branchTaken .BGEU pos endAt = decide (endAt.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold itemsState itemsNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def distanceRoomNext (pos : Address) : SiteIndex :=
  if decide (16 ≤ pos.toNat) then 33 else 46

def distanceRoomState (base pos : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 45) .x17 16) (sitePC base (distanceRoomNext pos))

def distanceRoomTrace (base : Address) := [mark base 44,mark base 45]

theorem distanceRoom_run {p : Placement} {s : Machine} {base stop pos : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44)) (count : s.regs.get? .x20 = some pos) :
    BodyReplay base stop s (distanceRoomTrace base) (distanceRoomState base pos s) ∧
      Kept s (distanceRoomState base pos s) := by
  let t := advanceData s (sitePC base 45) .x17 16
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 44] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 44 pc
      (.Regidx 0) (.Regidx 17) 16 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 44 45 _ rfl] at run
    exact run
  have idx : t.regs.get? .x20 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
  have h : t.regs.get? .x17 = some 16#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 45 + ((-38) : BitVec 13).signExtend 64 = sitePC base 33 :=
    pc_add base 45 33 _ rfl
  have fall : fallPC base 45 = sitePC base 46 := pc_add base 45 46 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 45) rfl) rfl
  have path := branch_register (region t kt rfl) 45 (read_put _ _ _) next.compressed
    (.Regidx 20) (.Regidx 17) (-38) .BGEU rfl pos 16#64 idx h (by rw [edge]; exact site_even next 33)
  dsimp only at path
  have pick : branchTaken .BGEU pos 16#64 = decide (16 ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold distanceRoomState distanceRoomNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def duplicateEndNext (pos endAt : Address) : SiteIndex :=
  if decide (endAt.toNat ≤ pos.toNat) then 57 else 51

def duplicateEndState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (duplicateEndNext pos endAt))

def duplicateEndTrace (base : Address) := [mark base 50]

theorem duplicateEnd_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 50)) (count : s.regs.get? .x7 = some pos) (bound : s.regs.get? .x20 = some endAt) :
    BodyReplay base stop s (duplicateEndTrace base) (duplicateEndState base pos endAt s) ∧
      Kept s (duplicateEndState base pos endAt s) := by
  have edge : sitePC base 50 + ((22) : BitVec 13).signExtend 64 = sitePC base 57 :=
    pc_add base 50 57 _ rfl
  have fall : fallPC base 50 = sitePC base 51 := pc_add base 50 51 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 50) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 50 pc next.compressed
    (.Regidx 7) (.Regidx 20) (22) .BGEU rfl pos endAt count bound (by rw [edge]; exact site_even next 57)
  dsimp only at path
  have pick : branchTaken .BGEU pos endAt = decide (endAt.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold duplicateEndState duplicateEndNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def resultsNext (pos endAt : Address) : SiteIndex :=
  if decide (endAt.toNat ≤ pos.toNat) then 111 else 65

def resultsState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (resultsNext pos endAt))

def resultsTrace (base : Address) := [mark base 64]

theorem results_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 64)) (count : s.regs.get? .x25 = some pos) (bound : s.regs.get? .x20 = some endAt) :
    BodyReplay base stop s (resultsTrace base) (resultsState base pos endAt s) ∧
      Kept s (resultsState base pos endAt s) := by
  have edge : sitePC base 64 + ((154) : BitVec 13).signExtend 64 = sitePC base 111 :=
    pc_add base 64 111 _ rfl
  have fall : fallPC base 64 = sitePC base 65 := pc_add base 64 65 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 64) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 64 pc next.compressed
    (.Regidx 25) (.Regidx 20) (154) .BGEU rfl pos endAt count bound (by rw [edge]; exact site_even next 111)
  dsimp only at path
  have pick : branchTaken .BGEU pos endAt = decide (endAt.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold resultsState resultsNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def resultRoomNext (pos : Address) : SiteIndex :=
  if decide (16 ≤ pos.toNat) then 111 else 67

def resultRoomState (base pos : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 66) .x17 16) (sitePC base (resultRoomNext pos))

def resultRoomTrace (base : Address) := [mark base 65,mark base 66]

theorem resultRoom_run {p : Placement} {s : Machine} {base stop pos : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 65)) (count : s.regs.get? .x21 = some pos) :
    BodyReplay base stop s (resultRoomTrace base) (resultRoomState base pos s) ∧
      Kept s (resultRoomState base pos s) := by
  let t := advanceData s (sitePC base 66) .x17 16
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 65] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 65 pc
      (.Regidx 0) (.Regidx 17) 16 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 65 66 _ rfl] at run
    exact run
  have idx : t.regs.get? .x21 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
  have h : t.regs.get? .x17 = some 16#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 66 + ((148) : BitVec 13).signExtend 64 = sitePC base 111 :=
    pc_add base 66 111 _ rfl
  have fall : fallPC base 66 = sitePC base 67 := pc_add base 66 67 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 66) rfl) rfl
  have path := branch_register (region t kt rfl) 66 (read_put _ _ _) next.compressed
    (.Regidx 21) (.Regidx 17) (148) .BGEU rfl pos 16#64 idx h (by rw [edge]; exact site_even next 111)
  dsimp only at path
  have pick : branchTaken .BGEU pos 16#64 = decide (16 ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold resultRoomState resultRoomNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def slotRoomNext (pos : Address) : SiteIndex :=
  if decide (16 ≤ pos.toNat) then 64 else 90

def slotRoomState (base pos : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 89) .x17 16) (sitePC base (slotRoomNext pos))

def slotRoomTrace (base : Address) := [mark base 88,mark base 89]

theorem slotRoom_run {p : Placement} {s : Machine} {base stop pos : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 88)) (count : s.regs.get? .x21 = some pos) :
    BodyReplay base stop s (slotRoomTrace base) (slotRoomState base pos s) ∧
      Kept s (slotRoomState base pos s) := by
  let t := advanceData s (sitePC base 89) .x17 16
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 88] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 88 pc
      (.Regidx 0) (.Regidx 17) 16 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 88 89 _ rfl] at run
    exact run
  have idx : t.regs.get? .x21 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
  have h : t.regs.get? .x17 = some 16#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 89 + ((-80) : BitVec 13).signExtend 64 = sitePC base 64 :=
    pc_add base 89 64 _ rfl
  have fall : fallPC base 89 = sitePC base 90 := pc_add base 89 90 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 89) rfl) rfl
  have path := branch_register (region t kt rfl) 89 (read_put _ _ _) next.compressed
    (.Regidx 21) (.Regidx 17) (-80) .BGEU rfl pos 16#64 idx h (by rw [edge]; exact site_even next 64)
  dsimp only at path
  have pick : branchTaken .BGEU pos 16#64 = decide (16 ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold slotRoomState slotRoomNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnFindNode.RISCV64
