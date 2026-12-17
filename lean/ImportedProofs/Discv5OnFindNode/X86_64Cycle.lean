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

theorem beginSelect_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.beginSelect ds) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .beginSelect) s (Inv l i d code initial (.results ds 0 [])) := by
  have h : Parsing l i d code initial (sitePC initial.rip 47) (limit i.query) ds s := w
  obtain ⟨path,cursor⟩ := beginSelect_run o.entry (h.toPinned.cursor o guard)
  have step := travel_beginSelect initial.rip s
  have pins := step.pins h.toPinned cursor.pc
  apply local_step path (by intro a; cases a)
  exact ⟨pins,by rw [(step.data)]; exact h.kept,h.valid,by rw [(step.data)]; exact h.cells,
    empty _ _ _,by decide,h.nDist,rfl,rfl⟩

theorem done_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.done ds n ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .done) s (Inv l i d code initial (.results ds n ys)) := by
  have h : Choosing l i d code initial (sitePC initial.rip 81) ds n ys s := w
  obtain ⟨path,cursor⟩ := endMembers_run o.entry (h.toPinned.cursor o guard) (o.valid _)
  have step := travel_endMembers initial.rip s
  have pins := step.pins h.toPinned cursor.pc
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) h.baseReg rfl rfl

theorem last_rule (o : Start l i d code initial)
    (last : j+1 = 442)
    (w : Inv l i d code initial (.step ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .step) s (Inv l i d code initial (.done ds n ys)) := by
  have h : Scanning l i d code initial (sitePC initial.rip 78) ds n ys dist j s := w
  obtain ⟨path,cursor⟩ := step_run o.entry (h.toPinned.cursor o guard) h.remaining (o.valid _)
  have step := travel_stepped initial.rip (num (442-j)) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : memberTarget (num (442-j)) = 81 := by
    rw [show 442-j = 1 by omega]
    rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.toChoosing.move pins (step.data) h.baseReg rfl rfl

theorem step_rule (o : Start l i d code initial)
    (more : j+1 < 442)
    (w : Inv l i d code initial (.step ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .step) s (Inv l i d code initial (.scan ds n ys dist (j+1))) := by
  have h : Scanning l i d code initial (sitePC initial.rip 78) ds n ys dist j s := w
  obtain ⟨path,cursor⟩ := step_run o.entry (h.toPinned.cursor o guard) h.remaining (o.valid _)
  have step := travel_stepped initial.rip (num (442-j)) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : memberTarget (num (442-j)) = 64 := by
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
  · change s.regs.rbx + 448 = _
    rw [h.peer,member_step]
  · change s.regs.rbp - 1#64 = _
    rw [h.remaining,minus]

end Discv5.OnFindNode.X86_64
