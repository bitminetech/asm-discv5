import ImportedProofs.Discv5OnPong.RISCV64FrameA
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {c : Driver p base l i d code initial}

theorem seqTest_rule (_o : Start p base l i d code initial)
    (ok : number i.query 1 ≠ none)
    (w : Inv p base l i d code initial .seqTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .seqTest) s (Inv p base l i d code initial .saveSeq) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have live : number i.query 1 = some (sequenceOf i) := present_value 0 ok
  have value := word _ live
  rw [live] at status
  have test : s.regs.get? .x11 = some 1#64 := status
  obtain ⟨path,_⟩ := item_uintResult_run guard h.pc test
  have step := travel_item_uintResult base 1#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : item_uintResultTarget 1#64 = 24 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [(step.data p)]; exact clean,
    full,
    ok,
    by rw [item_uintResultState,branch_other _ _ _ (by decide) (by decide)]; exact value⟩

theorem invalidSeq_rule (_o : Start p base l i d code initial)
    (bad : ¬ (number i.query 1 ≠ none))
    (w : Inv p base l i d code initial .seqTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .seqTest) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have miss := not_not.mp bad
  rw [miss] at status
  have test : s.regs.get? .x11 = some 0#64 := status
  obtain ⟨path,_⟩ := item_uintResult_run guard h.pc test
  have step := travel_item_uintResult base 0#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : item_uintResultTarget 0#64 = 99 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,rejected (not_selected (.inr (.inl miss))) (by rw [(step.data p)]; exact clean)⟩

theorem matchTest_rule (o : Start p base l i d code initial)
    (ok : matched i ≠ none)
    (w : Inv p base l i d code initial .matchTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .matchTest) s (Inv p base l i d code initial .saveRequest) := by
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  have selected := select_request full decoded ok
  rw [record_address selected] at value
  have test := value
  have nz := record_nonzero o.before.valid (matched_valid selected.hit).1
  obtain ⟨path,_⟩ := request_matchResult_run guard h.pc test
  have step := travel_request_matchResult base (record l (indexOf i)).base s
  have pins := step.pins h (branch_pc _ _)
  have pick : request_matchResultTarget (record l (indexOf i)).base = 34 := by unfold request_matchResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [(step.data p)]; exact clean,
    selected,
    by rw [request_matchResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [request_matchResultState,branch_other _ _ _ (by decide) (by decide)]; exact value⟩

theorem noRequest_rule (_o : Start p base l i d code initial)
    (bad : ¬ (matched i ≠ none))
    (w : Inv p base l i d code initial .matchTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .matchTest) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,seq,value⟩ := w
  have miss := not_not.mp bad
  rw [requestAddress,miss] at value
  have test : s.regs.get? .x10 = some 0#64 := value
  obtain ⟨path,_⟩ := request_matchResult_run guard h.pc test
  have step := travel_request_matchResult base 0#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : request_matchResultTarget 0#64 = 99 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,rejected (not_selected (.inr (.inr miss))) (by rw [(step.data p)]; exact clean)⟩

theorem ipTest_rule (o : Start p base l i d code initial)
    (ok : i.query.children[2]? ≠ none)
    (w : Inv p base l i d code initial .ipTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .ipTest) s (Inv p base l i d code initial .ipKind) := by
  obtain ⟨h,clean,selected,seq,req,test⟩ := w
  have nz := o.before.decoded.live_ip o.before.valid ok
  obtain ⟨path,_⟩ := msg_field_4Result_run guard h.pc test
  have step := travel_msg_field_4Result base (ipRoot l i.query) s
  have pins := step.pins h (branch_pc _ _)
  have pick : msg_field_4ResultTarget (ipRoot l i.query) = 39 := by unfold msg_field_4ResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [(step.data p)]; exact clean,
    selected,
    by rw [msg_field_4ResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [msg_field_4ResultState,branch_other _ _ _ (by decide) (by decide)]; exact req,
    nz,
    by rw [msg_field_4ResultState,branch_other _ _ _ (by decide) (by decide)]; exact test⟩

theorem noAddress_rule (o : Start p base l i d code initial)
    (bad : ¬ (i.query.children[2]? ≠ none))
    (w : Inv p base l i d code initial .ipTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .ipTest) s (Inv p base l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,test⟩ := w
  have miss := not_not.mp bad
  have zero : ipRoot l i.query = 0#64 := field_missing l (r := 2) miss
  have absent := o.before.decoded.missing o.before.valid zero
  obtain ⟨path,_⟩ := msg_field_4Result_run guard h.pc test
  have step := travel_msg_field_4Result base (ipRoot l i.query) s
  have pins := step.pins h (branch_pc _ _)
  have pick : msg_field_4ResultTarget (ipRoot l i.query) = 82 := by rw [zero]; rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [msg_field_4ResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [msg_field_4ResultState,branch_other _ _ _ (by decide) (by decide)]; exact req,
    skipped_ip absent (by rw [(step.data p)]; exact clean)⟩

theorem portTest_rule (_o : Start p base l i d code initial)
    (ok : number i.query 3 ≠ none)
    (w : Inv p base l i d code initial .portTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .portTest) s (Inv p base l i d code initial .portBound) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,status,word⟩ := w
  have live : number i.query 3 = some (portOf i) := present_value 0 ok
  have value := word _ live
  rw [live] at status
  have test : s.regs.get? .x11 = some 1#64 := status
  obtain ⟨path,_⟩ := item_uint_6Result_run guard h.pc test
  have step := travel_item_uint_6Result base 1#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : item_uint_6ResultTarget 1#64 = 55 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [(step.data p)]; exact clean,
    selected,
    by rw [item_uint_6ResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [item_uint_6ResultState,branch_other _ _ _ (by decide) (by decide)]; exact req,
    proper,
    by rw [item_uint_6ResultState,branch_other _ _ _ (by decide) (by decide)]; exact ptr,
    by rw [item_uint_6ResultState,branch_other _ _ _ (by decide) (by decide)]; exact size,
    ok,
    by rw [item_uint_6ResultState,branch_other _ _ _ (by decide) (by decide)]; exact value⟩

theorem invalidPort_rule (_o : Start p base l i d code initial)
    (bad : ¬ (number i.query 3 ≠ none))
    (w : Inv p base l i d code initial .portTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .portTest) s (Inv p base l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,status,word⟩ := w
  have miss := not_not.mp bad
  rw [miss] at status
  have test : s.regs.get? .x11 = some 0#64 := status
  obtain ⟨path,_⟩ := item_uint_6Result_run guard h.pc test
  have step := travel_item_uint_6Result base 0#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : item_uint_6ResultTarget 0#64 = 82 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [item_uint_6ResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [item_uint_6ResultState,branch_other _ _ _ (by decide) (by decide)]; exact req,
    skipped_port (.inl miss) (by rw [(step.data p)]; exact clean)⟩

theorem room_rule (o : Start p base l i d code initial)
    (ok : 80 ≤ d.capacity - 24 - d.used)
    (w : Inv p base l i d code initial .room s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .room) s (Inv p base l i d code initial .writePort) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,port,choice⟩ := w
  obtain ⟨test,reserved⟩ := choice.resolve_right (fun b => b.2.1 ok)
  have nz := slot_nonzero o.before.valid ok
  obtain ⟨path,_⟩ := actionResult_run guard h.pc test
  have step := travel_actionResult base (slot l d).base s
  have pins := step.pins h (branch_pc _ _)
  have pick : actionResultTarget (slot l d).base = 63 := by unfold actionResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact req,
    loc,
    len,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact ptr,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact size,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact port,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact test,
    by rw [(step.data p)]; exact reserved⟩

theorem full_rule (_o : Start p base l i d code initial)
    (bad : ¬ (80 ≤ d.capacity - 24 - d.used))
    (w : Inv p base l i d code initial .room s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .room) s (Inv p base l i d code initial .retire) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,port,choice⟩ := w
  obtain ⟨test,_,clean⟩ := choice.resolve_left (fun b => bad b.2.changed.room)
  obtain ⟨path,_⟩ := actionResult_run guard h.pc test
  have step := travel_actionResult base 0 s
  have pins := step.pins h (branch_pc _ _)
  have pick : actionResultTarget 0 = 82 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [actionResultState,branch_other _ _ _ (by decide) (by decide)]; exact req,
    skipped_room bad (by rw [(step.data p)]; exact clean)⟩

theorem findTest_rule (o : Start p base l i d code initial)
    (ok : found i (indexOf i) ≠ none)
    (w : Inv p base l i d code initial .findTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .findTest) s (Inv p base l i d code initial .compare) := by
  obtain ⟨h,selected,seq,closed,value⟩ := w
  have hit := peer_present ok
  rw [foundAddress,hit] at value
  have test : s.regs.get? .x10 = some (member l (peerOf i)) := value
  have nz := found_nonzero o.before.valid hit
  obtain ⟨path,_⟩ := node_findResult_run guard h.pc test
  have step := travel_node_findResult base (member l (peerOf i)) s
  have pins := step.pins h (branch_pc _ _)
  have pick : node_findResultTarget (member l (peerOf i)) = 90 := by unfold node_findResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [node_findResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [(step.data p)]; exact closed,
    ok,
    by rw [node_findResultState,branch_other _ _ _ (by decide) (by decide)]; exact test⟩

theorem noPeer_rule (_o : Start p base l i d code initial)
    (bad : ¬ (found i (indexOf i) ≠ none))
    (w : Inv p base l i d code initial .findTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .findTest) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,selected,seq,closed,value⟩ := w
  have miss := not_not.mp bad
  have stop : refresh i (sequenceOf i) (indexOf i) = none := by
    change (found i (indexOf i)).bind _ = _
    rw [miss]
    rfl
  rw [foundAddress,miss] at value
  have test : s.regs.get? .x10 = some 0#64 := value
  obtain ⟨path,_⟩ := node_findResult_run guard h.pc test
  have step := travel_node_findResult base 0#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : node_findResultTarget 0#64 = 99 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,finished selected stop (by rw [(step.data p)]; exact closed)⟩

end Discv5.OnPong.RISCV64
