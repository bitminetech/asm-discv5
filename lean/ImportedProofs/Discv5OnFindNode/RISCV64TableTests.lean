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

theorem results_rule (_o : Start p base l i d code initial)
    (lt : n < ds.length)
    (w : Inv p base l i d code initial (.results ds n ys) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .results) s (Inv p base l i d code initial (.room ds n ys)) := by
  change Choosing p base l i d code initial (sitePC base 64) ds n ys s at w
  have h := w
  obtain ⟨path,_⟩ := results_run guard h.toPinned.pc h.baseReg h.nDist
  have step := travel_results base (num n) (num ds.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : resultsNext (num n) (num ds.length) = 65 := by
    have lim : ds.length ≤ 1280 := Nat.le_trans h.valid.size (by decide)
    simp [resultsNext,num_nat lim,num_nat (Nat.le_trans (Nat.le_of_lt lt) lim),lt]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data p) (by simp (disch := decide) only [resultsState,branch_other]; exact h.baseReg) (by simp (disch := decide) only [resultsState,branch_other]) (by simp (disch := decide) only [resultsState,branch_other])

theorem exhausted_rule (o : Start p base l i d code initial)
    (ok : selected i = some ys)
    (w : Inv p base l i d code initial (.results ds ds.length ys) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .results) s (Inv p base l i d code initial .measure) := by
  change Choosing p base l i d code initial (sitePC base 64) ds ds.length ys s at w
  have h := w
  obtain ⟨path,_⟩ := results_run guard h.toPinned.pc h.baseReg h.nDist
  have step := travel_results base (num ds.length) (num ds.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : resultsNext (num ds.length) (num ds.length) = 111 := by
    simp [resultsNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact Choosing.pack o (h.move pins (step.data p) (by simp (disch := decide) only [resultsState,branch_other]; exact h.baseReg) (by simp (disch := decide) only [resultsState,branch_other]) (by simp (disch := decide) only [resultsState,branch_other])) ok

theorem room_rule (_o : Start p base l i d code initial)
    (size : ys.length < 16)
    (w : Inv p base l i d code initial (.room ds n ys) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .room) s (Inv p base l i d code initial (.next ds n ys)) := by
  change Choosing p base l i d code initial (sitePC base 65) ds n ys s at w
  have h := w
  obtain ⟨path,_⟩ := resultRoom_run guard h.toPinned.pc h.outCount
  have step := travel_resultRoom base (num ys.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : resultRoomNext (num ys.length) = 67 := by
    simp [resultRoomNext,num_nat (by have := h.bound; omega : ys.length ≤ 1280),size]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data p) (by simp (disch := decide) only [resultRoomState,branch_other,advance_other]; exact h.baseReg) (by simp (disch := decide) only [resultRoomState,branch_other,advance_other]) (by simp (disch := decide) only [resultRoomState,branch_other,advance_other]), size⟩

theorem filled_rule (o : Start p base l i d code initial)
    (size : ys.length = 16)
      (ok : selected i = some ys)
    (w : Inv p base l i d code initial (.room ds n ys) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .room) s (Inv p base l i d code initial .measure) := by
  change Choosing p base l i d code initial (sitePC base 65) ds n ys s at w
  have h := w
  obtain ⟨path,_⟩ := resultRoom_run guard h.toPinned.pc h.outCount
  have step := travel_resultRoom base (num ys.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : resultRoomNext (num ys.length) = 111 := by
    rw [size]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact Choosing.pack o (h.move pins (step.data p) (by simp (disch := decide) only [resultRoomState,branch_other,advance_other]; exact h.baseReg) (by simp (disch := decide) only [resultRoomState,branch_other,advance_other]) (by simp (disch := decide) only [resultRoomState,branch_other,advance_other])) ok

theorem scan_rule (_o : Start p base l i d code initial)
    (dist j : Nat) (room : ys.length < 16)
    (w : Inv p base l i d code initial (.scan ds n ys dist j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .slotRoom) s (Inv p base l i d code initial (.marker ds n ys dist j)) := by
  change Scanning p base l i d code initial (sitePC base 88) ds n ys dist j s at w
  have h := w
  obtain ⟨path,_⟩ := slotRoom_run guard h.toPinned.pc h.outCount
  have step := travel_slotRoom base (num ys.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : slotRoomNext (num ys.length) = 90 := by
    simp [slotRoomNext,num_nat (by have := h.bound; omega : ys.length ≤ 1280),room]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data p) ⟨(by simp (disch := decide) only [slotRoomState,branch_other,advance_other]),(by simp (disch := decide) only [slotRoomState,branch_other,advance_other]),(by simp (disch := decide) only [slotRoomState,branch_other,advance_other]),(by simp (disch := decide) only [slotRoomState,branch_other,advance_other]),(by simp (disch := decide) only [slotRoomState,branch_other,advance_other]),(by simp (disch := decide) only [slotRoomState,branch_other,advance_other])⟩, room⟩

theorem capped_rule (_o : Start p base l i d code initial)
    (dist j : Nat) (full : ys.length = 16)
    (w : Inv p base l i d code initial (.scan ds n ys dist j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .slotRoom) s (Inv p base l i d code initial (.results ds n ys)) := by
  change Scanning p base l i d code initial (sitePC base 88) ds n ys dist j s at w
  have h := w
  obtain ⟨path,_⟩ := slotRoom_run guard h.toPinned.pc h.outCount
  have step := travel_slotRoom base (num ys.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : slotRoomNext (num ys.length) = 64 := by
    rw [full]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.toChoosing.move pins (step.data p) (by simp (disch := decide) only [slotRoomState,branch_other,advance_other]; exact h.baseReg) (by simp (disch := decide) only [slotRoomState,branch_other,advance_other]) (by simp (disch := decide) only [slotRoomState,branch_other,advance_other])

end Discv5.OnFindNode.RISCV64
