import ImportedProofs.Discv5OnNodes.ARM64Ends

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

theorem Guard.follow (g : Guard initial s)
    (same : t.mem = s.mem) : Guard initial t := by
  unfold Guard at *
  rw [same]
  exact g

theorem idSize_rule (o : Start l i d code initial)
    (ok : i.id.length = 8)
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+72#64) 8 = true) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv l i d code initial .totalField) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨pathA,curA⟩ := readSize_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 28) + 72#64 = (l.scratch.base+72#64) by rw [h.work]) dataEq read
  have stepA := travel_readSize initial.pc (BitVec.ofNat 64 i.id.length) s
  have readVal : (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s).readReg64 (.gpr 9) = (BitVec.ofNat 64 i.id.length) := rfl
  obtain ⟨path,cursor⟩ := idSize_run o.entry curA readVal
  have step := stepA.trans (travel_idSize initial.pc (BitVec.ofNat 64 i.id.length) (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) = 8#64 := by
    rw [ok]
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 11 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    ok,
    arg⟩

theorem badId_rule (o : Start l i d code initial)
    (bad : ¬ (i.id.length = 8))
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+72#64) 8 = true) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨pathA,curA⟩ := readSize_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 28) + 72#64 = (l.scratch.base+72#64) by rw [h.work]) dataEq read
  have stepA := travel_readSize initial.pc (BitVec.ofNat 64 i.id.length) s
  have readVal : (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s).readReg64 (.gpr 9) = (BitVec.ofNat 64 i.id.length) := rfl
  obtain ⟨path,cursor⟩ := idSize_run o.entry curA readVal
  have step := stepA.trans (travel_idSize initial.pc (BitVec.ofNat 64 i.id.length) (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) ≠ 8#64 := by
    intro h
    apply bad
    exact data.size.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 111 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inl bad)) (by rw [step.data]; exact clean)⟩

theorem totalTest_rule (o : Start l i d code initial)
    (ok : number i.query 1 ≠ none)
    (w : Inv l i d code initial .totalTest s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .totalTest) s (Inv l i d code initial .saveCount) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have live : number i.query 1 = some (reported i) := present_value 0 ok
  have value := word _ live
  rw [live] at status
  have test : s.readReg64 (.gpr 1) = 1#64 := status
  obtain ⟨path,cursor⟩ := item_uintResult_run o.entry (h.cursor o guard) test
  have step := travel_item_uintResult initial.pc 1#64 s
  have pins := step.pins h cursor.pc
  have pick : item_uintResultTarget 1#64 = 17 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    full,
    ok,
    value⟩

theorem invalidTotal_rule (o : Start l i d code initial)
    (bad : ¬ (number i.query 1 ≠ none))
    (w : Inv l i d code initial .totalTest s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .totalTest) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have miss := not_not.mp bad
  rw [miss] at status
  have test : s.readReg64 (.gpr 1) = 0#64 := status
  obtain ⟨path,cursor⟩ := item_uintResult_run o.entry (h.cursor o guard) test
  have step := travel_item_uintResult initial.pc 0#64 s
  have pins := step.pins h cursor.pc
  have pick : item_uintResultTarget 0#64 = 111 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inl miss))) (by rw [step.data]; exact clean)⟩

theorem matchTest_rule (o : Start l i d code initial)
    (ok : matched i ≠ none)
    (w : Inv l i d code initial .matchTest s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .matchTest) s (Inv l i d code initial .select) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  have selected := select_request full decoded list ok
  rw [record_address selected] at value
  have test := value
  have nz := record_nonzero o.before.valid selected.index
  obtain ⟨path,cursor⟩ := request_matchResult_run o.entry (h.cursor o guard) test
  have step := travel_request_matchResult initial.pc (record l (indexOf i)).base s
  have pins := step.pins h cursor.pc
  have pick : request_matchResultTarget (record l (indexOf i)).base = 35 := by unfold request_matchResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    root,
    value⟩

theorem noRequest_rule (o : Start l i d code initial)
    (bad : ¬ (matched i ≠ none))
    (w : Inv l i d code initial .matchTest s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .matchTest) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  have miss := not_not.mp bad
  rw [requestAddress,miss] at value
  have test : s.readReg64 (.gpr 0) = 0#64 := value
  obtain ⟨path,cursor⟩ := request_matchResult_run o.entry (h.cursor o guard) test
  have step := travel_request_matchResult initial.pc 0#64 s
  have pins := step.pins h cursor.pc
  have pick : request_matchResultTarget 0#64 = 111 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inr (.inr miss)))) (by rw [step.data]; exact clean)⟩

theorem saveCount_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .saveCount s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .saveCount) s (Inv l i d code initial .recordsField) := by
  obtain ⟨h,clean,full,decoded,value⟩ := w
  obtain ⟨path,cursor⟩ := takeTotal_run o.entry (h.cursor o guard)
  have step := travel_takeTotal initial.pc s
  have pins := step.pins h cursor.pc
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    full,decoded,
    value⟩

end Discv5.OnNodes.ARM64
