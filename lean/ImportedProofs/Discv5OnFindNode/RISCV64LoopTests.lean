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

theorem more_rule (o : Start p base l i d code initial)
    (child : OnFindNode.Child i.query j z) (lt : j < limit i.query)
    (w : Inv p base l i d code initial (.inspect j ds) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .inspect) s (Inv p base l i d code initial (.item j ds z)) := by
  change Parsing p base l i d code initial (sitePC base 33) j ds s at w
  have h := w
  obtain ⟨path,_⟩ := items_run guard h.toPinned.pc h.ix h.limitReg
  have step := travel_items base (num j) (num (limit i.query)) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : itemsNext (num j) (num (limit i.query)) = 34 := by
    have lim := Nat.le_trans (child_bounds child).2.2 o.before.decoded.valid.1
    simp [itemsNext,num_nat lim,num_nat (Nat.le_trans (Nat.le_of_lt lt) lim),lt]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data p) (by simp (disch := decide) only [itemsState,branch_other]; exact h.ix) (by simp (disch := decide) only [itemsState,branch_other]) (by simp (disch := decide) only [itemsState,branch_other]) (by simp (disch := decide) only [itemsState,branch_other]), child⟩

theorem collected_rule (_o : Start p base l i d code initial)
    (_ok : accepted i.query = some ds)
    (w : Inv p base l i d code initial (.inspect (limit i.query) ds) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .inspect) s (Inv p base l i d code initial (.beginSelect ds)) := by
  change Parsing p base l i d code initial (sitePC base 33) (limit i.query) ds s at w
  have h := w
  obtain ⟨path,_⟩ := items_run guard h.toPinned.pc h.ix h.limitReg
  have step := travel_items base (num (limit i.query)) (num (limit i.query)) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : itemsNext (num (limit i.query)) (num (limit i.query)) = 62 := by
    simp [itemsNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data p) (by simp (disch := decide) only [itemsState,branch_other]; exact h.ix) (by simp (disch := decide) only [itemsState,branch_other]) (by simp (disch := decide) only [itemsState,branch_other]) (by simp (disch := decide) only [itemsState,branch_other])

theorem probe_rule (_o : Start p base l i d code initial)
    (lt : n < ds.length)
    (w : Inv p base l i d code initial (.probe j ds v n) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body (.probe n)) s (Inv p base l i d code initial (.compare j ds v n)) := by
  change Probing p base l i d code initial (sitePC base 50) j ds v n s at w
  have h := w
  obtain ⟨path,_⟩ := duplicateEnd_run guard h.toPinned.pc h.idx h.nDist
  have step := travel_duplicateEnd base (num n) (num ds.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : duplicateEndNext (num n) (num ds.length) = 51 := by
    have lim : ds.length ≤ 1280 := Nat.le_trans h.valid.size (by decide)
    simp [duplicateEndNext,num_nat lim,num_nat (Nat.le_trans (Nat.le_of_lt lt) lim),lt]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨⟨h.toParsing.move pins (step.data p) (by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.ix) (by simp (disch := decide) only [duplicateEndState,branch_other]) (by simp (disch := decide) only [duplicateEndState,branch_other]) (by simp (disch := decide) only [duplicateEndState,branch_other]),(by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.value),(by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.idx),(by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.arr),h.room⟩, lt⟩

theorem endProbe_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.probe j ds v ds.length) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body (.probe ds.length)) s (Inv p base l i d code initial (.insert j ds v)) := by
  change Probing p base l i d code initial (sitePC base 50) j ds v ds.length s at w
  have h := w
  obtain ⟨path,_⟩ := duplicateEnd_run guard h.toPinned.pc h.idx h.nDist
  have step := travel_duplicateEnd base (num ds.length) (num ds.length) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  have pick : duplicateEndNext (num ds.length) (num ds.length) = 57 := by
    simp [duplicateEndNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.toParsing.move pins (step.data p) (by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.ix) (by simp (disch := decide) only [duplicateEndState,branch_other]) (by simp (disch := decide) only [duplicateEndState,branch_other]) (by simp (disch := decide) only [duplicateEndState,branch_other]),(by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.value),(by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.idx),(by simp (disch := decide) only [duplicateEndState,branch_other]; exact h.arr),h.room⟩

end Discv5.OnFindNode.RISCV64
