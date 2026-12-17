import ImportedProofs.Discv5OnFindNode.RISCV64Follow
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

theorem duplicate_rule (_o : Start p base l i d code initial)
    (same : ds[n]? = some v.toNat)
    (w : Inv p base l i d code initial (.compare j ds v n) s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)) :
    Total (Step c) (Audit c) (.body (.compare n)) s (Inv p base l i d code initial (.inspect j ds)) := by
  obtain ⟨h,lt⟩ := w
  have cell := h.cells n lt
  have loc : ((num n <<< 3) + (l.scratch.base+13280#64)) + 0#64 = distances l n := by
    rw [BitVec.add_zero,BitVec.add_comm]
    rfl
  have read' : ∀ t, Kept s t → t.mem = s.mem →
      WordRead p t (((num n <<< 3) + (l.scratch.base+13280#64)) + 0#64) := by rw [loc]; exact read
  have word : mappedBytes (view p s) (((num n <<< 3) + (l.scratch.base+13280#64)) + 0#64) 8 = num ds[n] := by
    rw [loc,← view_word]
    exact cell
  obtain ⟨pathA,keptA⟩ := priorDistance_run guard h.toPinned.pc h.idx h.arr read' word
  have stepA := travel_priorDistance base (num n) (l.scratch.base+13280#64) (num ds[n]) s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have raw : (priorDistanceState base (num n) (l.scratch.base+13280#64) (num ds[n]) s).regs.get? .x28 = some ((num ds[n])) := by unfold priorDistanceState; exact advance_here _ _ _ _ (by decide)
  have value : (priorDistanceState base (num n) (l.scratch.base+13280#64) (num ds[n]) s).regs.get? .x22 = some (v) := (by simp (disch := decide) only [priorDistanceState,advance_other]; exact h.value)
  have prior := h.toParsing.move pinsA (stepA.data p) (by simp (disch := decide) only [priorDistanceState,advance_other]; exact h.ix) (by simp (disch := decide) only [priorDistanceState,advance_other]) (by simp (disch := decide) only [priorDistanceState,advance_other]) (by simp (disch := decide) only [priorDistanceState,advance_other])
  obtain ⟨path,_⟩ := duplicate_run guardA pinsA.pc raw value
  have step := travel_duplicate base (num ds[n]) v (priorDistanceState base (num n) (l.scratch.base+13280#64) (num ds[n]) s)
  have pins := step.pins pinsA (branch_pc _ _)
  have pick : duplicateNext (num ds[n]) v = 33 := by
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at same
    simp [duplicateNext,same,num]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  exact prior.move pins (step.data p) (by simp (disch := decide) only [duplicateState,branch_other]; exact prior.ix) (by simp (disch := decide) only [duplicateState,branch_other]) (by simp (disch := decide) only [duplicateState,branch_other]) (by simp (disch := decide) only [duplicateState,branch_other])

theorem other_rule (_o : Start p base l i d code initial)
    (diff : ds[n]? ≠ some v.toNat)
    (w : Inv p base l i d code initial (.compare j ds v n) s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)) :
    Total (Step c) (Audit c) (.body (.compare n)) s (Inv p base l i d code initial (.advance j ds v n)) := by
  obtain ⟨h,lt⟩ := w
  have cell := h.cells n lt
  have loc : ((num n <<< 3) + (l.scratch.base+13280#64)) + 0#64 = distances l n := by
    rw [BitVec.add_zero,BitVec.add_comm]
    rfl
  have read' : ∀ t, Kept s t → t.mem = s.mem →
      WordRead p t (((num n <<< 3) + (l.scratch.base+13280#64)) + 0#64) := by rw [loc]; exact read
  have word : mappedBytes (view p s) (((num n <<< 3) + (l.scratch.base+13280#64)) + 0#64) 8 = num ds[n] := by
    rw [loc,← view_word]
    exact cell
  obtain ⟨pathA,keptA⟩ := priorDistance_run guard h.toPinned.pc h.idx h.arr read' word
  have stepA := travel_priorDistance base (num n) (l.scratch.base+13280#64) (num ds[n]) s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have raw : (priorDistanceState base (num n) (l.scratch.base+13280#64) (num ds[n]) s).regs.get? .x28 = some ((num ds[n])) := by unfold priorDistanceState; exact advance_here _ _ _ _ (by decide)
  have value : (priorDistanceState base (num n) (l.scratch.base+13280#64) (num ds[n]) s).regs.get? .x22 = some (v) := (by simp (disch := decide) only [priorDistanceState,advance_other]; exact h.value)
  have prior := h.toParsing.move pinsA (stepA.data p) (by simp (disch := decide) only [priorDistanceState,advance_other]; exact h.ix) (by simp (disch := decide) only [priorDistanceState,advance_other]) (by simp (disch := decide) only [priorDistanceState,advance_other]) (by simp (disch := decide) only [priorDistanceState,advance_other])
  obtain ⟨path,_⟩ := duplicate_run guardA pinsA.pc raw value
  have step := travel_duplicate base (num ds[n]) v (priorDistanceState base (num n) (l.scratch.base+13280#64) (num ds[n]) s)
  have pins := step.pins pinsA (branch_pc _ _)
  have pick : duplicateNext (num ds[n]) v = 55 := by
    have ne : num ds[n] ≠ v := by
      intro e
      apply diff
      have eq := congrArg BitVec.toNat e
      rw [num_nat (by have := h.valid.range ds[n] (List.getElem_mem lt); omega)] at eq
      rw [List.getElem?_eq_getElem lt,eq]
    simp [duplicateNext,ne]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  refine ⟨prior.move pins (step.data p) (by simp (disch := decide) only [duplicateState,branch_other]; exact prior.ix) (by simp (disch := decide) only [duplicateState,branch_other]) (by simp (disch := decide) only [duplicateState,branch_other]) (by simp (disch := decide) only [duplicateState,branch_other]),?_,?_,?_,h.room⟩
  · simp (disch := decide) only [duplicateState,branch_other]; exact value
  · simp (disch := decide) only [duplicateState,branch_other,priorDistanceState,advance_other]
    exact h.idx
  · simp (disch := decide) only [duplicateState,branch_other,priorDistanceState,advance_other]
    exact h.arr

end Discv5.OnFindNode.RISCV64
