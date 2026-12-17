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

theorem beginSelect_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.beginSelect ds) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .beginSelect) s (Inv l i d code initial (.results ds 0 [])) := by
  have h : Parsing l i d code initial (sitePC initial.pc 51) (limit i.query) ds s := w
  obtain ⟨path,cursor⟩ := beginSelect_run o.entry (h.toPinned.cursor o guard)
  have step := travel_beginSelect initial.pc s
  have pins := step.pins h.toPinned cursor.pc
  apply local_step path (by intro a; cases a)
  exact ⟨pins,by rw [(step.data)]; exact h.kept,h.valid,by rw [(step.data)]; exact h.cells,
    empty _ _ _,by decide,h.nDist,rfl,rfl⟩

theorem done_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.done ds n ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .done) s (Inv l i d code initial (.results ds n ys)) := by
  have h : Choosing l i d code initial (sitePC initial.pc 90) ds n ys s := w
  obtain ⟨path,cursor⟩ := endMembers_run o.entry (h.toPinned.cursor o guard)
  have step := travel_endMembers initial.pc s
  have pins := step.pins h.toPinned cursor.pc
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) h.baseReg rfl rfl

theorem last_rule (o : Start l i d code initial)
    (last : j+1 = 442)
    (w : Inv l i d code initial (.step ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .step) s (Inv l i d code initial (.done ds n ys)) := by
  have h : Scanning l i d code initial (sitePC initial.pc 87) ds n ys dist j s := w
  obtain ⟨path,cursor⟩ := step_run o.entry (h.toPinned.cursor o guard) h.remaining
  have step := travel_stepped initial.pc (num (442-j)) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : memberTarget (num (442-j)) = 90 := by
    rw [show 442-j = 1 by omega]
    rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.toChoosing.move pins (step.data) h.baseReg rfl rfl

theorem step_rule (o : Start l i d code initial)
    (more : j+1 < 442)
    (w : Inv l i d code initial (.step ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .step) s (Inv l i d code initial (.scan ds n ys dist (j+1))) := by
  have h : Scanning l i d code initial (sitePC initial.pc 87) ds n ys dist j s := w
  obtain ⟨path,cursor⟩ := step_run o.entry (h.toPinned.cursor o guard) h.remaining
  have step := travel_stepped initial.pc (num (442-j)) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : memberTarget (num (442-j)) = 70 := by
    have ne : num (442-j) ≠ 1#64 := by
      intro eq
      have val := congrArg BitVec.toNat eq
      rw [num_nat (by omega),show (1#64).toNat = 1 by rfl] at val
      omega
    rw [memberTarget,if_neg ne]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  have minus : num (442-j) - 1#64 = num (442-(j+1)) := by
    rw [show 442-j = 442-(j+1)+1 by omega,← num_inc]
    exact BitVec.add_sub_cancel _ _
  refine ⟨h.toChoosing.move pins (step.data) h.baseReg rfl rfl,h.value,h.small,more,?_,?_⟩
  · change s.readReg64 (.gpr 25) + 448 = _
    rw [h.peer,member_step]
  · exact minus

end Discv5.OnFindNode.ARM64
