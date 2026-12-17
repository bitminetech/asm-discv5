import ImportedProofs.Discv5OnFindNode.ARM64Move
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

theorem skip_rule (o : Start l i d code initial)
    (bad : (i.table.slots j).marker ≠ 1)
    (w : Inv l i d code initial (.marker ds n ys dist j) s) (guard : Guard initial s)
    (read : s.mem.canRead (memberAt l j+104) 1 = true) :
    Total (Step c) (Audit c) (.body (.marker j)) s (Inv l i d code initial (.step ds n ys dist j)) := by
  obtain ⟨h,room⟩ := w
  have value := (o.before.keep h.kept).routing.marker j h.fit
  obtain ⟨path,cursor⟩ := marker_run o.entry (h.toPinned.cursor o guard) h.peer read value
  have step := travel_marked initial.pc (i.table.slots j).marker s
  have pins := step.pins h.toPinned cursor.pc
  have pick : markerTarget (i.table.slots j).marker = 87 := by
    simp [markerTarget,markerJump]
    exact bad
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem member_rule (o : Start l i d code initial)
    (ok : (i.table.slots j).marker = 1)
    (w : Inv l i d code initial (.marker ds n ys dist j) s) (guard : Guard initial s)
    (read : s.mem.canRead (memberAt l j+104) 1 = true) :
    Total (Step c) (Audit c) (.body (.marker j)) s (Inv l i d code initial (.live ds n ys dist j)) := by
  obtain ⟨h,room⟩ := w
  have value := (o.before.keep h.kept).routing.marker j h.fit
  obtain ⟨path,cursor⟩ := marker_run o.entry (h.toPinned.cursor o guard) h.peer read value
  have step := travel_marked initial.pc (i.table.slots j).marker s
  have pins := step.pins h.toPinned cursor.pc
  have pick : markerTarget (i.table.slots j).marker = 75 := by
    rw [ok]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,room,ok⟩

theorem stale_rule (o : Start l i d code initial)
    (bad : (i.table.slots j).live = 0)
    (w : Inv l i d code initial (.live ds n ys dist j) s) (guard : Guard initial s)
    (read : s.mem.canRead (memberAt l j+106) 1 = true) :
    Total (Step c) (Audit c) (.body (.live j)) s (Inv l i d code initial (.step ds n ys dist j)) := by
  obtain ⟨h,room,markedSlot⟩ := w
  have value := (o.before.keep h.kept).routing.live j h.fit markedSlot
  obtain ⟨path,cursor⟩ := inactive_run o.entry (h.toPinned.cursor o guard) h.peer read value
  have step := travel_checkedLive initial.pc (i.table.slots j).live s
  have pins := step.pins h.toPinned cursor.pc
  have pick : inactiveTarget (i.table.slots j).live = 87 := by
    rw [bad]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem live_rule (o : Start l i d code initial)
    (ok : (i.table.slots j).live ≠ 0)
    (w : Inv l i d code initial (.live ds n ys dist j) s) (guard : Guard initial s)
    (read : s.mem.canRead (memberAt l j+106) 1 = true) :
    Total (Step c) (Audit c) (.body (.live j)) s (Inv l i d code initial (.distance ds n ys dist j)) := by
  obtain ⟨h,room,markedSlot⟩ := w
  have value := (o.before.keep h.kept).routing.live j h.fit markedSlot
  obtain ⟨path,cursor⟩ := inactive_run o.entry (h.toPinned.cursor o guard) h.peer read value
  have step := travel_checkedLive initial.pc (i.table.slots j).live s
  have pins := step.pins h.toPinned cursor.pc
  have pick : inactiveTarget (i.table.slots j).live = 77 := by
    simp [inactiveTarget,inactiveJump]
    exact ok
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,room,markedSlot,ok⟩

theorem mismatch_rule (o : Start l i d code initial)
    (diff : distance i j ≠ dist)
    (w : Inv l i d code initial (.matchId ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .matchId) s (Inv l i d code initial (.step ds n ys dist j)) := by
  obtain ⟨h,room,result⟩ := w
  obtain ⟨path,cursor⟩ := mismatch_run o.entry (h.toPinned.cursor o guard) result h.value
  have step := travel_mismatch initial.pc (num (distance i j)) (num dist) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : mismatchNext (num (distance i j)) (num dist) = 87 := by
    have ne : num (distance i j) ≠ num dist := by
      intro e
      apply diff
      have eq := congrArg BitVec.toNat e
      rw [num_nat (by have := peer_range i j; omega),num_nat (by have := h.small; omega)] at eq
      exact eq
    simp [mismatchNext,ne]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem matchId_rule (o : Start l i d code initial)
    (same : distance i j = dist)
    (w : Inv l i d code initial (.matchId ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .matchId) s (Inv l i d code initial (.put ds n ys dist j)) := by
  obtain ⟨h,room,result⟩ := w
  obtain ⟨path,cursor⟩ := mismatch_run o.entry (h.toPinned.cursor o guard) result h.value
  have step := travel_mismatch initial.pc (num (distance i j)) (num dist) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : mismatchNext (num (distance i j)) (num dist) = 83 := by
    rw [same]; simp [mismatchNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,room⟩

end Discv5.OnFindNode.ARM64
