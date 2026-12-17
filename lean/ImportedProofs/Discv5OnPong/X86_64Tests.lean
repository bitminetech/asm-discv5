import ImportedProofs.Discv5OnPong.X86_64FrameA
namespace Discv5.OnPong.X86_64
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

variable {c : Driver l i d code initial}

theorem seqTest_rule (o : Start l i d code initial)
    (ok : number i.query 1 ≠ none)
    (w : Inv l i d code initial .seqTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .seqTest) s (Inv l i d code initial .saveSeq) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have live : number i.query 1 = some (sequenceOf i) := present_value 0 ok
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

theorem invalidSeq_rule (o : Start l i d code initial)
    (bad : ¬ (number i.query 1 ≠ none))
    (w : Inv l i d code initial .seqTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .seqTest) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have miss := not_not.mp bad
  rw [miss] at status
  have test : s.regs.rdx = 0#64 := status
  obtain ⟨path,cursor⟩ := item_uintResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_item_uintResult initial.rip 0#64 s
  have pins := step.pins h cursor.pc
  have pick : item_uintResultTarget 0#64 = 94 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,rejected (not_selected (.inr (.inl miss))) (by rw [step.data]; exact clean)⟩

theorem matchTest_rule (o : Start l i d code initial)
    (ok : matched i ≠ none)
    (w : Inv l i d code initial .matchTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .matchTest) s (Inv l i d code initial .saveRequest) := by
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  have selected := select_request full decoded ok
  rw [record_address selected] at value
  have test := value
  have nz := record_nonzero o.before.valid (matched_valid selected.hit).1
  obtain ⟨path,cursor⟩ := request_matchResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_request_matchResult initial.rip (record l (indexOf i)).base s
  have pins := step.pins h cursor.pc
  have pick : request_matchResultTarget (record l (indexOf i)).base = 28 := by unfold request_matchResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    value⟩

theorem noRequest_rule (o : Start l i d code initial)
    (bad : ¬ (matched i ≠ none))
    (w : Inv l i d code initial .matchTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .matchTest) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  have miss := not_not.mp bad
  rw [requestAddress,miss] at value
  have test : s.regs.rax = 0#64 := value
  obtain ⟨path,cursor⟩ := request_matchResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_request_matchResult initial.rip 0#64 s
  have pins := step.pins h cursor.pc
  have pick : request_matchResultTarget 0#64 = 94 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,rejected (not_selected (.inr (.inr miss))) (by rw [step.data]; exact clean)⟩

theorem ipTest_rule (o : Start l i d code initial)
    (ok : i.query.children[2]? ≠ none)
    (w : Inv l i d code initial .ipTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .ipTest) s (Inv l i d code initial .ipKind) := by
  obtain ⟨h,clean,selected,seq,req,test⟩ := w
  have nz := o.before.decoded.live_ip o.before.valid ok
  obtain ⟨path,cursor⟩ := msg_field_4Result_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_msg_field_4Result initial.rip (ipRoot l i.query) s
  have pins := step.pins h cursor.pc
  have pick : msg_field_4ResultTarget (ipRoot l i.query) = 34 := by unfold msg_field_4ResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    nz,
    test⟩

theorem noAddress_rule (o : Start l i d code initial)
    (bad : ¬ (i.query.children[2]? ≠ none))
    (w : Inv l i d code initial .ipTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .ipTest) s (Inv l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,test⟩ := w
  have miss := not_not.mp bad
  have zero : ipRoot l i.query = 0#64 := field_missing l (r := 2) miss
  have absent := o.before.decoded.missing o.before.valid zero
  obtain ⟨path,cursor⟩ := msg_field_4Result_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_msg_field_4Result initial.rip (ipRoot l i.query) s
  have pins := step.pins h cursor.pc
  have pick : msg_field_4ResultTarget (ipRoot l i.query) = 76 := by rw [zero]; rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    skipped_ip absent (by rw [step.data]; exact clean)⟩

theorem portTest_rule (o : Start l i d code initial)
    (ok : number i.query 3 ≠ none)
    (w : Inv l i d code initial .portTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .portTest) s (Inv l i d code initial .portBound) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,status,word⟩ := w
  have live : number i.query 3 = some (portOf i) := present_value 0 ok
  have value := word _ live
  rw [live] at status
  have test : s.regs.rdx = 1#64 := status
  obtain ⟨path,cursor⟩ := item_uint_6Result_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_item_uint_6Result initial.rip 1#64 s
  have pins := step.pins h cursor.pc
  have pick : item_uint_6ResultTarget 1#64 = 50 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    proper,
    ptr,
    size,
    ok,
    value⟩

theorem invalidPort_rule (o : Start l i d code initial)
    (bad : ¬ (number i.query 3 ≠ none))
    (w : Inv l i d code initial .portTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .portTest) s (Inv l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,status,word⟩ := w
  have miss := not_not.mp bad
  rw [miss] at status
  have test : s.regs.rdx = 0#64 := status
  obtain ⟨path,cursor⟩ := item_uint_6Result_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_item_uint_6Result initial.rip 0#64 s
  have pins := step.pins h cursor.pc
  have pick : item_uint_6ResultTarget 0#64 = 76 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    skipped_port (.inl miss) (by rw [step.data]; exact clean)⟩

theorem room_rule (o : Start l i d code initial)
    (ok : 80 ≤ d.capacity - 24 - d.used)
    (w : Inv l i d code initial .room s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .room) s (Inv l i d code initial .writePort) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,port,choice⟩ := w
  obtain ⟨test,reserved⟩ := choice.resolve_right (fun b => b.2.1 ok)
  have nz := slot_nonzero o.before.valid ok
  obtain ⟨path,cursor⟩ := actionResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_actionResult initial.rip (slot l d).base s
  have pins := step.pins h cursor.pc
  have pick : actionResultTarget (slot l d).base = 59 := by unfold actionResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    loc,
    len,
    ptr,
    size,
    by rw [step.data]; exact port,
    test,
    by rw [step.data]; exact reserved⟩

theorem full_rule (o : Start l i d code initial)
    (bad : ¬ (80 ≤ d.capacity - 24 - d.used))
    (w : Inv l i d code initial .room s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .room) s (Inv l i d code initial .retire) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,port,choice⟩ := w
  obtain ⟨test,_,clean⟩ := choice.resolve_left (fun b => bad b.2.changed.room)
  obtain ⟨path,cursor⟩ := actionResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_actionResult initial.rip 0 s
  have pins := step.pins h cursor.pc
  have pick : actionResultTarget 0 = 76 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    skipped_room bad (by rw [step.data]; exact clean)⟩

theorem findTest_rule (o : Start l i d code initial)
    (ok : found i (indexOf i) ≠ none)
    (w : Inv l i d code initial .findTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .findTest) s (Inv l i d code initial .compare) := by
  obtain ⟨h,selected,seq,closed,value⟩ := w
  have hit := peer_present ok
  rw [foundAddress,hit] at value
  have test : s.regs.rax = (member l (peerOf i)) := value
  have nz := found_nonzero o.before.valid hit
  obtain ⟨path,cursor⟩ := node_findResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_node_findResult initial.rip (member l (peerOf i)) s
  have pins := step.pins h cursor.pc
  have pick : node_findResultTarget (member l (peerOf i)) = 85 := by unfold node_findResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    by rw [step.data]; exact closed,
    ok,
    test⟩

theorem noPeer_rule (o : Start l i d code initial)
    (bad : ¬ (found i (indexOf i) ≠ none))
    (w : Inv l i d code initial .findTest s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .findTest) s (Inv l i d code initial .leave) := by
  obtain ⟨h,selected,seq,closed,value⟩ := w
  have miss := not_not.mp bad
  have stop : refresh i (sequenceOf i) (indexOf i) = none := by
    change (found i (indexOf i)).bind _ = _
    rw [miss]
    rfl
  rw [foundAddress,miss] at value
  have test : s.regs.rax = 0#64 := value
  obtain ⟨path,cursor⟩ := node_findResult_run o.entry (h.cursor o guard) test (o.valid _)
  have step := travel_node_findResult initial.rip 0#64 s
  have pins := step.pins h cursor.pc
  have pick : node_findResultTarget 0#64 = 94 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,finished selected stop (by rw [step.data]; exact closed)⟩

end Discv5.OnPong.X86_64
