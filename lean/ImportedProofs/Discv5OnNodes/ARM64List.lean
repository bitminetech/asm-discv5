import ImportedProofs.Discv5OnNodes.ARM64First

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

theorem field_present (o : Start l i d code initial)
    (ok : i.query.children[2]? ≠ none) : field l i.query 2 ≠ 0#64 := by
  cases e : i.query.children[2]? with
  | none => contradiction
  | some x => exact o.before.decoded.field_nonzero o.before.valid (r := 2) e

theorem present_rule (o : Start l i d code initial)
    (ok : i.query.children[2]? ≠ none)
    (w : Inv l i d code initial .present s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .present) s (Inv l i d code initial .kind) := by
  obtain ⟨h,clean,full,decoded,seq,test⟩ := w
  have nz := field_present o ok
  obtain ⟨path,cursor⟩ := msg_field_2Result_run o.entry (h.cursor o guard) test
  have step := travel_msg_field_2Result initial.pc (field l i.query 2) s
  have pins := step.pins h cursor.pc
  have pick : msg_field_2ResultTarget (field l i.query 2) = 22 := by unfold msg_field_2ResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    full,decoded,
    seq,
    ok,
    test⟩

theorem missing_rule (o : Start l i d code initial)
    (bad : ¬ (i.query.children[2]? ≠ none))
    (w : Inv l i d code initial .present s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .present) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,seq,test⟩ := w
  have miss := not_not.mp bad
  have zero : field l i.query 2 = 0#64 := OnPong.field_missing l (r := 2) miss
  have absent : entries i.query = none := by simp [entries,miss]
  obtain ⟨path,cursor⟩ := msg_field_2Result_run o.entry (h.cursor o guard) test
  have step := travel_msg_field_2Result initial.pc (field l i.query 2) s
  have pins := step.pins h cursor.pc
  have pick : msg_field_2ResultTarget (field l i.query 2) = 111 := by rw [zero]; rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inr (.inl absent)))) (by rw [step.data]; exact clean)⟩

theorem kind_rule (o : Start l i d code initial)
    (ok : entries i.query ≠ none)
    (w : Inv l i d code initial .kind s) (guard : Guard initial s)
    (read : s.mem.canRead (field l i.query 2) 8 = true) :
    Total (Step c) (Audit c) (.body .kind) s (Inv l i d code initial .saveRoot) := by
  obtain ⟨h,clean,full,decoded,seq,present,value⟩ := w
  have live := field_present o present
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (field l i.query 2) = (s.mem.read64 (field l i.query 2)) := rfl
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 0#64 = (field l i.query 2) by rw [value,BitVec.add_zero]) dataEq read
  have stepA := travel_readKind initial.pc (s.mem.read64 (field l i.query 2)) s
  have readVal : (readKindState initial.pc (s.mem.read64 (field l i.query 2)) s).readReg64 (.gpr 9) = (s.mem.read64 (field l i.query 2)) := rfl
  obtain ⟨path,cursor⟩ := kind_run o.entry curA readVal
  have step := stepA.trans (travel_kind initial.pc (s.mem.read64 (field l i.query 2)) (readKindState initial.pc (s.mem.read64 (field l i.query 2)) s))
  have pins := step.pins h cursor.pc
  have branch : (s.mem.read64 (field l i.query 2)) = 2#64 := by
    exact (kind_eq data.decoded live).mpr ok
  have pick : kindNext (s.mem.read64 (field l i.query 2)) = 26 := by simp [kindNext]; exact branch
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    full,decoded,ok,
    seq,
    value⟩

theorem notList_rule (o : Start l i d code initial)
    (bad : ¬ (entries i.query ≠ none))
    (w : Inv l i d code initial .kind s) (guard : Guard initial s)
    (read : s.mem.canRead (field l i.query 2) 8 = true) :
    Total (Step c) (Audit c) (.body .kind) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,seq,present,value⟩ := w
  have live := field_present o present
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (field l i.query 2) = (s.mem.read64 (field l i.query 2)) := rfl
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 0#64 = (field l i.query 2) by rw [value,BitVec.add_zero]) dataEq read
  have stepA := travel_readKind initial.pc (s.mem.read64 (field l i.query 2)) s
  have readVal : (readKindState initial.pc (s.mem.read64 (field l i.query 2)) s).readReg64 (.gpr 9) = (s.mem.read64 (field l i.query 2)) := rfl
  obtain ⟨path,cursor⟩ := kind_run o.entry curA readVal
  have step := stepA.trans (travel_kind initial.pc (s.mem.read64 (field l i.query 2)) (readKindState initial.pc (s.mem.read64 (field l i.query 2)) s))
  have pins := step.pins h cursor.pc
  have branch : (s.mem.read64 (field l i.query 2)) ≠ 2#64 := by
    exact fun e => bad ((kind_eq data.decoded live).mp e)
  have pick : kindNext (s.mem.read64 (field l i.query 2)) = 111 := by simp [kindNext]; exact branch
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inr (.inl (not_not.mp bad))))) (by rw [step.data]; exact clean)⟩

theorem saveRoot_rule (w : Inv l i d code initial .saveRoot s) :
    Total (Step c) (Audit c) (.body .saveRoot) s (Inv l i d code initial .loadId) :=
  local_step (.done s) (by intro e; cases e) w

end Discv5.OnNodes.ARM64
