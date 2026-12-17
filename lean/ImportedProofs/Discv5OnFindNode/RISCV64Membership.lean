import ImportedProofs.Discv5OnFindNode.RISCV64Move
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

theorem skip_rule (o : Start p base l i d code initial)
    (bad : (i.table.slots j).marker ≠ 1)
    (w : Inv p base l i d code initial (.marker ds n ys dist j) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 90)) (memberAt l j+104#64)) :
    Total (Step c) (Audit c) (.body (.marker j)) s (Inv p base l i d code initial (.step ds n ys dist j)) := by
  obtain ⟨h,room⟩ := w
  have value := (o.before.keep h.kept).routing.marker j h.fit
  obtain ⟨path,_⟩ := marker_run guard h.toPinned.pc h.peer read value
  have step := travel_marked base (i.table.slots j).marker s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : markerTarget (i.table.slots j).marker = 107 := by
    simp [markerTarget,markerJump]
    exact bad
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data p) ⟨(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other])⟩

theorem member_rule (o : Start p base l i d code initial)
    (ok : (i.table.slots j).marker = 1)
    (w : Inv p base l i d code initial (.marker ds n ys dist j) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 90)) (memberAt l j+104#64)) :
    Total (Step c) (Audit c) (.body (.marker j)) s (Inv p base l i d code initial (.live ds n ys dist j)) := by
  obtain ⟨h,room⟩ := w
  have value := (o.before.keep h.kept).routing.marker j h.fit
  obtain ⟨path,_⟩ := marker_run guard h.toPinned.pc h.peer read value
  have step := travel_marked base (i.table.slots j).marker s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : markerTarget (i.table.slots j).marker = 93 := by
    rw [ok]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data p) ⟨(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other]),(by simp (disch := decide) only [marked,branch_other,advance_other])⟩,room,ok⟩

theorem stale_rule (o : Start p base l i d code initial)
    (bad : (i.table.slots j).live = 0)
    (w : Inv p base l i d code initial (.live ds n ys dist j) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 93)) (memberAt l j+106#64)) :
    Total (Step c) (Audit c) (.body (.live j)) s (Inv p base l i d code initial (.step ds n ys dist j)) := by
  obtain ⟨h,room,markedSlot⟩ := w
  have value := (o.before.keep h.kept).routing.live j h.fit markedSlot
  obtain ⟨path,_⟩ := inactive_run guard h.toPinned.pc h.peer read value
  have step := travel_checkedLive base (i.table.slots j).live s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : inactiveTarget (i.table.slots j).live = 107 := by
    rw [bad]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data p) ⟨(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other])⟩

theorem live_rule (o : Start p base l i d code initial)
    (ok : (i.table.slots j).live ≠ 0)
    (w : Inv p base l i d code initial (.live ds n ys dist j) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 93)) (memberAt l j+106#64)) :
    Total (Step c) (Audit c) (.body (.live j)) s (Inv p base l i d code initial (.distance ds n ys dist j)) := by
  obtain ⟨h,room,markedSlot⟩ := w
  have value := (o.before.keep h.kept).routing.live j h.fit markedSlot
  obtain ⟨path,_⟩ := inactive_run guard h.toPinned.pc h.peer read value
  have step := travel_checkedLive base (i.table.slots j).live s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : inactiveTarget (i.table.slots j).live = 95 := by
    simp [inactiveTarget,inactiveJump]
    exact ok
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data p) ⟨(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other]),(by simp (disch := decide) only [checkedLive,branch_other,advance_other])⟩,room,markedSlot,ok⟩

theorem mismatch_rule (_o : Start p base l i d code initial)
    (diff : distance i j ≠ dist)
    (w : Inv p base l i d code initial (.matchId ds n ys dist j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .matchId) s (Inv p base l i d code initial (.step ds n ys dist j)) := by
  obtain ⟨h,room,result⟩ := w
  obtain ⟨path,_⟩ := mismatch_run guard h.toPinned.pc result h.value
  have step := travel_mismatch base (num (distance i j)) (num dist) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : mismatchNext (num (distance i j)) (num dist) = 107 := by
    have ne : num (distance i j) ≠ num dist := by
      intro e
      apply diff
      have eq := congrArg BitVec.toNat e
      rw [num_nat (by have := peer_range i j; omega),num_nat (by have := h.small; omega)] at eq
      exact eq
    simp [mismatchNext,ne]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data p) ⟨(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other])⟩

theorem matchId_rule (_o : Start p base l i d code initial)
    (same : distance i j = dist)
    (w : Inv p base l i d code initial (.matchId ds n ys dist j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .matchId) s (Inv p base l i d code initial (.put ds n ys dist j)) := by
  obtain ⟨h,room,result⟩ := w
  obtain ⟨path,_⟩ := mismatch_run guard h.toPinned.pc result h.value
  have step := travel_mismatch base (num (distance i j)) (num dist) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : mismatchNext (num (distance i j)) (num dist) = 100 := by
    rw [same]; simp [mismatchNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data p) ⟨(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other]),(by simp (disch := decide) only [mismatchState,branch_other])⟩,room⟩

end Discv5.OnFindNode.RISCV64
