import ImportedProofs.Discv5OnFindNode.ARM64Follow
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

theorem duplicate_rule (o : Start l i d code initial)
    (same : ds[n]? = some v.toNat)
    (w : Inv l i d code initial (.compare j ds v n) s) (guard : Guard initial s)
    (read : s.mem.canRead (distances l n) 8 = true) :
    Total (Step c) (Audit c) (.body (.compare n)) s (Inv l i d code initial (.inspect j ds)) := by
  obtain ⟨h,lt⟩ := w
  have cell := h.cells n lt
  have loc : s.readReg64 (.gpr 10) + (s.readReg64 (.gpr 11) <<< 3) = distances l n := by
    rw [h.arr,h.idx]
    rfl
  have word : s.mem.read64 (distances l n) = num ds[n] := cell
  obtain ⟨pathA,curA⟩ := priorDistance_run o.entry (h.toPinned.cursor o guard) loc word read
  have stepA := travel_priorDistance initial.pc (num ds[n]) s
  have pinsA := stepA.pins h.toPinned curA.pc
  have guardA := Guard.follow guard stepA.mem
  have raw : (priorDistanceState initial.pc (num ds[n]) s).readReg64 (.gpr 12) = (num ds[n]) := rfl
  have value : (priorDistanceState initial.pc (num ds[n]) s).readReg64 (.gpr 24) = v := h.value
  have prior := h.toParsing.move pinsA (stepA.data) h.ix rfl rfl rfl
  obtain ⟨path,cur⟩ := duplicate_run o.entry (pinsA.cursor o guardA) raw value
  have step := travel_duplicate initial.pc (num ds[n]) v (priorDistanceState initial.pc (num ds[n]) s)
  have pins := step.pins pinsA cur.pc
  have pick : duplicateNext (num ds[n]) v = 25 := by
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at same
    simp [duplicateNext,same,num]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  exact prior.move pins (step.data) prior.ix rfl rfl rfl

theorem other_rule (o : Start l i d code initial)
    (diff : ds[n]? ≠ some v.toNat)
    (w : Inv l i d code initial (.compare j ds v n) s) (guard : Guard initial s)
    (read : s.mem.canRead (distances l n) 8 = true) :
    Total (Step c) (Audit c) (.body (.compare n)) s (Inv l i d code initial (.advance j ds v n)) := by
  obtain ⟨h,lt⟩ := w
  have cell := h.cells n lt
  have loc : s.readReg64 (.gpr 10) + (s.readReg64 (.gpr 11) <<< 3) = distances l n := by
    rw [h.arr,h.idx]
    rfl
  have word : s.mem.read64 (distances l n) = num ds[n] := cell
  obtain ⟨pathA,curA⟩ := priorDistance_run o.entry (h.toPinned.cursor o guard) loc word read
  have stepA := travel_priorDistance initial.pc (num ds[n]) s
  have pinsA := stepA.pins h.toPinned curA.pc
  have guardA := Guard.follow guard stepA.mem
  have raw : (priorDistanceState initial.pc (num ds[n]) s).readReg64 (.gpr 12) = (num ds[n]) := rfl
  have value : (priorDistanceState initial.pc (num ds[n]) s).readReg64 (.gpr 24) = v := h.value
  have prior := h.toParsing.move pinsA (stepA.data) h.ix rfl rfl rfl
  obtain ⟨path,cur⟩ := duplicate_run o.entry (pinsA.cursor o guardA) raw value
  have step := travel_duplicate initial.pc (num ds[n]) v (priorDistanceState initial.pc (num ds[n]) s)
  have pins := step.pins pinsA cur.pc
  have pick : duplicateNext (num ds[n]) v = 46 := by
    have ne : num ds[n] ≠ v := by
      intro e
      apply diff
      have eq := congrArg BitVec.toNat e
      rw [num_nat (by have := h.valid.range ds[n] (List.getElem_mem lt); omega)] at eq
      rw [List.getElem?_eq_getElem lt,eq]
    simp [duplicateNext,ne]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  refine ⟨prior.move pins (step.data) prior.ix rfl rfl rfl,h.value,h.idx,h.arr,h.room⟩

end Discv5.OnFindNode.ARM64
