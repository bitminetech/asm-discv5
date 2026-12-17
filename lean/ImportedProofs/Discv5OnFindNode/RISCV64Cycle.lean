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

theorem beginSelect_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.beginSelect ds) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .beginSelect) s (Inv p base l i d code initial (.results ds 0 [])) := by
  have h : Parsing p base l i d code initial (sitePC base 62) (limit i.query) ds s := w
  obtain ⟨path,_⟩ := beginSelect_run guard h.toPinned.pc
  have step := travel_beginSelect base s
  have pins := step.pins h.toPinned (advance_pc _ _ _ _)
  apply local_step path (by intro a; cases a)
  exact ⟨pins,by rw [(step.data p)]; exact h.kept,h.valid,by rw [(step.data p)]; exact h.cells,
    empty _ _ _,by decide,(by simp (disch := decide) only [beginSelectState,advance_other]; exact h.nDist),(by simp (disch := decide) only [beginSelectState,advance_other,advance_here]; rfl),
    (by unfold beginSelectState; exact advance_here _ _ _ _ (by decide))⟩

theorem done_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.done ds n ys) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .done) s (Inv p base l i d code initial (.results ds n ys)) := by
  have h : Choosing p base l i d code initial (sitePC base 110) ds n ys s := w
  obtain ⟨path,_⟩ := endMembers_run guard h.toPinned.pc
  have step := travel_endMembers base s
  have pins := step.pins h.toPinned (branch_pc _ _)
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data p) (by simp (disch := decide) only [endMembersState,branch_other]; exact h.baseReg) (by simp (disch := decide) only [endMembersState,branch_other]) (by simp (disch := decide) only [endMembersState,branch_other])

theorem last_rule (_o : Start p base l i d code initial)
    (last : j+1 = 442)
    (w : Inv p base l i d code initial (.step ds n ys dist j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .step) s (Inv p base l i d code initial (.done ds n ys)) := by
  have h : Scanning p base l i d code initial (sitePC base 107) ds n ys dist j s := w
  obtain ⟨path,_⟩ := step_run guard h.toPinned.pc h.peer h.remaining
  have step := travel_stepped base (memberAt l j) (num (442-j)) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : memberTarget (num (442-j)) = 110 := by
    rw [show 442-j = 1 by omega]
    rfl
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.toChoosing.move pins (step.data p) (by simp (disch := decide) only [stepped,branch_other,advance_other]; exact h.baseReg) (by simp (disch := decide) only [stepped,branch_other,advance_other]) (by simp (disch := decide) only [stepped,branch_other,advance_other])

theorem step_rule (_o : Start p base l i d code initial)
    (more : j+1 < 442)
    (w : Inv p base l i d code initial (.step ds n ys dist j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .step) s (Inv p base l i d code initial (.scan ds n ys dist (j+1))) := by
  have h : Scanning p base l i d code initial (sitePC base 107) ds n ys dist j s := w
  obtain ⟨path,_⟩ := step_run guard h.toPinned.pc h.peer h.remaining
  have step := travel_stepped base (memberAt l j) (num (442-j)) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : memberTarget (num (442-j)) = 88 := by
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
  refine ⟨h.toChoosing.move pins (step.data p) (by simp (disch := decide) only [stepped,branch_other,advance_other]; exact h.baseReg) (by simp (disch := decide) only [stepped,branch_other,advance_other]) (by simp (disch := decide) only [stepped,branch_other,advance_other]),?_,h.small,more,?_,?_⟩
  · unfold Wanted
    simp (disch := decide) only [stepped,branch_other,advance_other]
    exact h.value
  · simp (disch := decide) only [stepped,branch_other,advance_other,advance_here]
    exact congrArg some (member_step l j)
  · simp (disch := decide) only [stepped,branch_other,advance_here,minus]

end Discv5.OnFindNode.RISCV64
