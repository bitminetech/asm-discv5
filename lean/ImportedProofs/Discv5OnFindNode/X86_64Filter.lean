import ImportedProofs.Discv5OnFindNode.X86_64Follow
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

theorem high_rule (o : Start l i d code initial)
    (large : 256 < v.toNat)
    (w : Inv l i d code initial (.range j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .range) s (Inv l i d code initial (.inspect j ds)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨path,cur⟩ := tooFar_run o.entry (h.toPinned.cursor o guard) value (o.valid _)
  have step := travel_tooFar initial.rip v s
  have pins := step.pins h.toPinned cur.pc
  have pick : tooFarNext v = 23 := by
    simp [tooFarNext,large]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) h.ix rfl rfl rfl

theorem low_rule (o : Start l i d code initial)
    (small : v.toNat ≤ 256)
    (w : Inv l i d code initial (.range j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .range) s (Inv l i d code initial (.capacity j ds v)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨path,cur⟩ := tooFar_run o.entry (h.toPinned.cursor o guard) value (o.valid _)
  have step := travel_tooFar initial.rip v s
  have pins := step.pins h.toPinned cur.pc
  have pick : tooFarNext v = 35 := by
    simp [tooFarNext,Nat.not_lt.mpr small]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) h.ix rfl rfl rfl,value⟩

theorem full_rule (o : Start l i d code initial)
    (filled : ds.length = 16)
    (w : Inv l i d code initial (.capacity j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.capacity ds.length)) s (Inv l i d code initial (.inspect j ds)) := by
  obtain ⟨h,_⟩ := w
  obtain ⟨pathA,curA⟩ := distanceRoom_run o.entry (h.toPinned.cursor o guard) h.nDist (o.valid _)
  have stepA := travel_distanceRoom initial.rip (num ds.length) s
  have pinsA := stepA.pins h.toPinned curA.pc
  have pick : distanceRoomNext (num ds.length) = 23 := by
    rw [filled]; rfl
  rw [pick] at pinsA
  have before := h.move pinsA (stepA.data) h.ix rfl rfl rfl
  refine local_step ?_ (by intro a; cases a) before
  rw [localTrace,if_pos filled]
  exact pathA

theorem space_rule (o : Start l i d code initial)
    (room : ds.length < 16)
    (w : Inv l i d code initial (.capacity j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.capacity ds.length)) s (Inv l i d code initial (.probe j ds v 0)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨pathA,curA⟩ := distanceRoom_run o.entry (h.toPinned.cursor o guard) h.nDist (o.valid _)
  have stepA := travel_distanceRoom initial.rip (num ds.length) s
  have pinsA := stepA.pins h.toPinned curA.pc
  have guardA := Guard.follow guard stepA.mem
  have pick : distanceRoomNext (num ds.length) = 37 := by
    simp [distanceRoomNext,num_nat (by omega : ds.length ≤ 1280),room]
  rw [pick] at pinsA
  have before := h.move pinsA (stepA.data) h.ix rfl rfl rfl
  obtain ⟨path,cur⟩ := beginUnique_run o.entry (before.toPinned.cursor o guardA)
  have step := travel_beginUnique initial.rip (distanceRoomState initial.rip (num ds.length) s)
  have pins := step.pins before.toPinned cur.pc
  have raw : (distanceRoomState initial.rip (num ds.length) s).regs.rax = v := value
  refine local_step (t := (beginUniqueState initial.rip  (distanceRoomState initial.rip (num ds.length) s))) ?_ (by intro a; cases a) ?_
  · rw [localTrace,if_neg (Nat.ne_of_lt room)]
    exact pathA.append path
  · exact ⟨before.move pins (step.data) before.ix rfl rfl rfl,raw,
      rfl,room⟩

theorem advance_rule (o : Start l i d code initial)
    (_lt : n < ds.length)
    (w : Inv l i d code initial (.advance j ds v n) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .advance) s (Inv l i d code initial (.probe j ds v (n+1))) := by
  have h : Probing l i d code initial (sitePC initial.rip 42) j ds v n s := w
  obtain ⟨path,cur⟩ := skipPrior_run o.entry (h.toPinned.cursor o guard) (o.valid _)
  have step := travel_skipPrior initial.rip s
  have pins := step.pins h.toPinned cur.pc
  apply local_step path (by intro a; cases a)
  refine ⟨h.toParsing.move pins (step.data) h.ix rfl rfl rfl,h.value,?_,h.room⟩
  change s.regs.rcx + 1 = num (n+1)
  rw [h.idx,num_inc]

end Discv5.OnFindNode.X86_64
