import ImportedProofs.Discv5OnFindNode.X86_64Move
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

theorem results_rule (o : Start l i d code initial)
    (lt : n < ds.length)
    (w : Inv l i d code initial (.results ds n ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .results) s (Inv l i d code initial (.room ds n ys)) := by
  change Choosing l i d code initial (sitePC initial.rip 49) ds n ys s at w
  have h := w
  obtain ⟨path,cursor⟩ := results_run o.entry (h.toPinned.cursor o guard) h.baseReg h.nDist (o.valid _)
  have step := travel_results initial.rip (num n) (num ds.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : resultsNext (num n) (num ds.length) = 51 := by
    have lim : ds.length ≤ 1280 := Nat.le_trans h.valid.size (by decide)
    simp [resultsNext,num_nat lim,num_nat (Nat.le_trans (Nat.le_of_lt lt) lim),lt]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) h.baseReg rfl rfl

theorem exhausted_rule (o : Start l i d code initial)
    (ok : selected i = some ys)
    (w : Inv l i d code initial (.results ds ds.length ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .results) s (Inv l i d code initial .measure) := by
  change Choosing l i d code initial (sitePC initial.rip 49) ds ds.length ys s at w
  have h := w
  obtain ⟨path,cursor⟩ := results_run o.entry (h.toPinned.cursor o guard) h.baseReg h.nDist (o.valid _)
  have step := travel_results initial.rip (num ds.length) (num ds.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : resultsNext (num ds.length) (num ds.length) = 82 := by
    simp [resultsNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact Choosing.pack o (h.move pins (step.data) h.baseReg rfl rfl) ok

theorem room_rule (o : Start l i d code initial)
    (size : ys.length < 16)
    (w : Inv l i d code initial (.room ds n ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .room) s (Inv l i d code initial (.next ds n ys)) := by
  change Choosing l i d code initial (sitePC initial.rip 51) ds n ys s at w
  have h := w
  obtain ⟨path,cursor⟩ := resultRoom_run o.entry (h.toPinned.cursor o guard) h.outCount (o.valid _)
  have step := travel_resultRoom initial.rip (num ys.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : resultRoomNext (num ys.length) = 53 := by
    simp [resultRoomNext,num_nat (by have := h.bound; omega : ys.length ≤ 1280),size]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) h.baseReg rfl rfl, size⟩

theorem filled_rule (o : Start l i d code initial)
    (size : ys.length = 16)
      (ok : selected i = some ys)
    (w : Inv l i d code initial (.room ds n ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .room) s (Inv l i d code initial .measure) := by
  change Choosing l i d code initial (sitePC initial.rip 51) ds n ys s at w
  have h := w
  obtain ⟨path,cursor⟩ := resultRoom_run o.entry (h.toPinned.cursor o guard) h.outCount (o.valid _)
  have step := travel_resultRoom initial.rip (num ys.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : resultRoomNext (num ys.length) = 82 := by
    rw [size]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact Choosing.pack o (h.move pins (step.data) h.baseReg rfl rfl) ok

theorem scan_rule (o : Start l i d code initial)
    (dist j : Nat) (room : ys.length < 16)
    (w : Inv l i d code initial (.scan ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .slotRoom) s (Inv l i d code initial (.marker ds n ys dist j)) := by
  change Scanning l i d code initial (sitePC initial.rip 64) ds n ys dist j s at w
  have h := w
  obtain ⟨path,cursor⟩ := slotRoom_run o.entry (h.toPinned.cursor o guard) h.outCount (o.valid _)
  have step := travel_slotRoom initial.rip (num ys.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : slotRoomNext (num ys.length) = 66 := by
    simp [slotRoomNext,num_nat (by have := h.bound; omega : ys.length ≤ 1280),room]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl⟩, room⟩

theorem capped_rule (o : Start l i d code initial)
    (dist j : Nat) (full : ys.length = 16)
    (w : Inv l i d code initial (.scan ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .slotRoom) s (Inv l i d code initial (.results ds n ys)) := by
  change Scanning l i d code initial (sitePC initial.rip 64) ds n ys dist j s at w
  have h := w
  obtain ⟨path,cursor⟩ := slotRoom_run o.entry (h.toPinned.cursor o guard) h.outCount (o.valid _)
  have step := travel_slotRoom initial.rip (num ys.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : slotRoomNext (num ys.length) = 49 := by
    rw [full]; rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.toChoosing.move pins (step.data) h.baseReg rfl rfl

end Discv5.OnFindNode.X86_64
