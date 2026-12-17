import ImportedProofs.Discv5OnNodes.X86_64Ends

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

theorem Guard.follow (g : Guard initial s)
    (_same : t.mem = s.mem) : Guard initial t := by
  unfold Guard at *
  exact g

theorem idSize_rule (o : Start l i d code initial)
    (ok : i.id.length = 8)
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .idSize) s (Inv l i d code initial .totalField) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (byteView s.mem).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : s.mem.readSize .q (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨path,cursor⟩ := idSize_run o.entry (h.cursor o guard) h.work raw (o.valid _)
  have step := travel_idSize initial.rip (BitVec.ofNat 64 i.id.length) s
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) = 8#64 := by
    rw [ok]
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 10 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    ok,
    arg⟩

theorem badId_rule (o : Start l i d code initial)
    (bad : ¬ (i.id.length = 8))
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .idSize) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (byteView s.mem).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : s.mem.readSize .q (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨path,cursor⟩ := idSize_run o.entry (h.cursor o guard) h.work raw (o.valid _)
  have step := travel_idSize initial.rip (BitVec.ofNat 64 i.id.length) s
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) ≠ 8#64 := by
    intro h
    apply bad
    exact data.size.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 95 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inl bad)) (by rw [step.data]; exact clean)⟩

theorem totalTest_rule (o : Start l i d code initial)
    (ok : number i.query 1 ≠ none)
    (w : Inv l i d code initial .totalTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .totalTest) s (Inv l i d code initial .saveCount) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have live : number i.query 1 = some (reported i) := present_value 0 ok
  have value := word _ live
  rw [live] at status
  have test : s.regs.rdx = 1#64 := status
  obtain ⟨path,cursor⟩ := item_uintResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_item_uintResult initial.rip 1#64 s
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
    Total (Step c) (Audit auth c) (.body .totalTest) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have miss := not_not.mp bad
  rw [miss] at status
  have test : s.regs.rdx = 0#64 := status
  obtain ⟨path,cursor⟩ := item_uintResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_item_uintResult initial.rip 0#64 s
  have pins := step.pins h cursor.pc
  have pick : item_uintResultTarget 0#64 = 95 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inl miss))) (by rw [step.data]; exact clean)⟩

theorem matchTest_rule (o : Start l i d code initial)
    (ok : matched i ≠ none)
    (w : Inv l i d code initial .matchTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .matchTest) s (Inv l i d code initial .select) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  have selected := select_request full decoded list ok
  rw [record_address selected] at value
  have test := value
  have nz := record_nonzero o.before.valid selected.index
  obtain ⟨path,cursor⟩ := request_matchResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_request_matchResult initial.rip (record l (indexOf i)).base s
  have pins := step.pins h cursor.pc
  have pick : request_matchResultTarget (record l (indexOf i)).base = 36 := by unfold request_matchResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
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
    Total (Step c) (Audit auth c) (.body .matchTest) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  have miss := not_not.mp bad
  rw [requestAddress,miss] at value
  have test : s.regs.rax = 0#64 := value
  obtain ⟨path,cursor⟩ := request_matchResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_request_matchResult initial.rip 0#64 s
  have pins := step.pins h cursor.pc
  have pick : request_matchResultTarget 0#64 = 95 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inr (.inr miss)))) (by rw [step.data]; exact clean)⟩

end Discv5.OnNodes.X86_64
