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

theorem high_rule (o : Start l i d code initial)
    (large : 256 < v.toNat)
    (w : Inv l i d code initial (.range j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .range) s (Inv l i d code initial (.inspect j ds)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨pathA,curA⟩ := takeValue_run o.entry (h.toPinned.cursor o guard)
  have stepA := travel_takeValue initial.pc s
  have pinsA := stepA.pins h.toPinned curA.pc
  have guardA := Guard.follow guard stepA.mem
  have before := h.move pinsA (stepA.data) h.ix rfl rfl rfl
  have raw : (takeValueState initial.pc  s).readReg64 (.gpr 24) = v := value
  obtain ⟨path,cur⟩ := tooFar_run o.entry (before.toPinned.cursor o guardA) raw
  have step := travel_tooFar initial.pc v (takeValueState initial.pc  s)
  have pins := step.pins before.toPinned cur.pc
  have pick : tooFarNext v = 25 := by
    simp [tooFarNext,large]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  exact before.move pins (step.data) before.ix rfl rfl rfl

theorem low_rule (o : Start l i d code initial)
    (small : v.toNat ≤ 256)
    (w : Inv l i d code initial (.range j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .range) s (Inv l i d code initial (.capacity j ds v)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨pathA,curA⟩ := takeValue_run o.entry (h.toPinned.cursor o guard)
  have stepA := travel_takeValue initial.pc s
  have pinsA := stepA.pins h.toPinned curA.pc
  have guardA := Guard.follow guard stepA.mem
  have before := h.move pinsA (stepA.data) h.ix rfl rfl rfl
  have raw : (takeValueState initial.pc  s).readReg64 (.gpr 24) = v := value
  obtain ⟨path,cur⟩ := tooFar_run o.entry (before.toPinned.cursor o guardA) raw
  have step := travel_tooFar initial.pc v (takeValueState initial.pc  s)
  have pins := step.pins before.toPinned cur.pc
  have pick : tooFarNext v = 36 := by
    simp [tooFarNext,Nat.not_lt.mpr small]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  exact ⟨before.move pins (step.data) before.ix rfl rfl rfl,raw⟩

theorem full_rule (o : Start l i d code initial)
    (filled : ds.length = 16)
    (w : Inv l i d code initial (.capacity j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body (.capacity ds.length)) s (Inv l i d code initial (.inspect j ds)) := by
  obtain ⟨h,_⟩ := w
  obtain ⟨pathA,curA⟩ := distanceRoom_run o.entry (h.toPinned.cursor o guard) h.nDist
  have stepA := travel_distanceRoom initial.pc (num ds.length) s
  have pinsA := stepA.pins h.toPinned curA.pc
  have pick : distanceRoomNext (num ds.length) = 25 := by
    rw [filled]; rfl
  rw [pick] at pinsA
  have before := h.move pinsA (stepA.data) h.ix rfl rfl rfl
  refine local_step ?_ (by intro a; cases a) before
  rw [localTrace,if_pos filled]
  exact pathA

theorem space_rule (o : Start l i d code initial)
    (room : ds.length < 16)
    (w : Inv l i d code initial (.capacity j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body (.capacity ds.length)) s (Inv l i d code initial (.probe j ds v 0)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨pathA,curA⟩ := distanceRoom_run o.entry (h.toPinned.cursor o guard) h.nDist
  have stepA := travel_distanceRoom initial.pc (num ds.length) s
  have pinsA := stepA.pins h.toPinned curA.pc
  have guardA := Guard.follow guard stepA.mem
  have pick : distanceRoomNext (num ds.length) = 38 := by
    simp [distanceRoomNext,num_nat (by omega : ds.length ≤ 1280),room]
  rw [pick] at pinsA
  have before := h.move pinsA (stepA.data) h.ix rfl rfl rfl
  obtain ⟨path,cur⟩ := beginUnique_run o.entry (before.toPinned.cursor o guardA)
  have step := travel_beginUnique initial.pc (distanceRoomState initial.pc (num ds.length) s)
  have pins := step.pins before.toPinned cur.pc
  have raw : (distanceRoomState initial.pc (num ds.length) s).readReg64 (.gpr 24) = v := value
  refine local_step (t := (beginUniqueState initial.pc  (distanceRoomState initial.pc (num ds.length) s))) ?_ (by intro a; cases a) ?_
  · rw [localTrace,if_neg (Nat.ne_of_lt room)]
    exact pathA.append path
  · exact ⟨before.move pins (step.data) before.ix rfl rfl rfl,raw,
      rfl,by change s.readReg64 (.gpr 28) + 13280#64 = _; rw [h.work],room⟩

theorem advance_rule (o : Start l i d code initial)
    (_lt : n < ds.length)
    (w : Inv l i d code initial (.advance j ds v n) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv l i d code initial (.probe j ds v (n+1))) := by
  have h : Probing l i d code initial (sitePC initial.pc 46) j ds v n s := w
  obtain ⟨path,cur⟩ := skipPrior_run o.entry (h.toPinned.cursor o guard)
  have step := travel_skipPrior initial.pc s
  have pins := step.pins h.toPinned cur.pc
  apply local_step path (by intro a; cases a)
  refine ⟨h.toParsing.move pins (step.data) h.ix rfl rfl rfl,h.value,?_,h.arr,h.room⟩
  change s.readReg64 (.gpr 11) + 1 = num (n+1)
  rw [h.idx,num_inc]

end Discv5.OnFindNode.ARM64
