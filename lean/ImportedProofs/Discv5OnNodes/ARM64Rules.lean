import ImportedProofs.Discv5OnNodes.ARM64Activate
import ImportedProofs.Discv5OnNodes.ARM64Prepare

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

open LookupAdvance (lookupArea)

structure Entry (c : Driver l i d code initial) : Prop where
  origin : Start l i d code initial
  rows : InputRows l i initial
  guard : ∀ op s, Reached c op s → Guard initial s
  leave_read : ∀ s, Reached c (.body .leave) s →
    Inv l i d code initial .leave s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  idSize_read : ∀ s, Reached c (.body .idSize) s →
    Inv l i d code initial .idSize s →
    s.mem.canRead (l.scratch.base+72#64) 8 = true
  badId_read : ∀ s, Reached c (.body .idSize) s →
    Inv l i d code initial .idSize s →
    s.mem.canRead (l.scratch.base+72#64) 8 = true
  totalField_host : ∀ s, Reached c .totalField s →
    Inv l i d code initial .totalField s →
    FieldMapping (msg_fieldCall initial.pc s) i.query code
  totalItem_host : ∀ s, Reached c .totalItem s →
    Inv l i d code initial .totalItem s →
    ItemUInt.ARM64.NodesMapping (item_uintCall initial.pc s) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv l i d code initial .loadId s →
    LoadBE.ARM64.NodesHost (load_beCall initial.pc s) code
  identify_host : ∀ s, Reached c .identify s →
    Inv l i d code initial .identify s →
    RequestMatch.ARM64.NodesHost code (request_matchCall initial.pc s)
  recordsField_host : ∀ s, Reached c .recordsField s →
    Inv l i d code initial .recordsField s →
    FieldMapping (msg_field_2Call initial.pc s) i.query code
  kind_read : ∀ s, Reached c (.body .kind) s →
    Inv l i d code initial .kind s →
    s.mem.canRead (field l i.query 2) 8 = true
  notList_read : ∀ s, Reached c (.body .kind) s →
    Inv l i d code initial .kind s →
    s.mem.canRead (field l i.query 2) 8 = true
  select_read : ∀ s, Reached c (.body .select) s →
    Inv l i d code initial .select s →
    s.mem.canRead (requestPtr l i + 126#64) 1 = true
  activate_indexRead : ∀ s, Reached c (.body .activate) s →
    Inv l i d code initial .activate s →
    s.mem.canRead (requestPtr l i + 127#64) 1 = true
  activate_stateRead : ∀ s, Reached c (.body .activate) s →
    Inv l i d code initial .activate s →
    s.mem.canRead (l.scratch.base + 8#64) 8 = true
  activate_flagRead : ∀ s, Reached c (.body .activate) s →
    Inv l i d code initial .activate s →
    s.mem.canRead ((lookupArea l (rowIndex i)).base + 32#64) 8 = true
  prepare_read : ∀ s, Reached c (.body .prepare) s →
    Inv l i d code initial .prepare s →
    s.mem.canRead (OnPong.header l+8#64) 8 = true
  prepare_readCount : ∀ s, Reached c (.body .prepare) s →
    Inv l i d code initial .prepare s →
    s.mem.canRead (field l i.query 2+24#64) 8 = true
  advance_read : ∀ j x s, Reached c (.body (.advance j)) s →
    Inv l i d code initial (.advance j x) s →
    s.mem.canRead ((OnPong.location l i.query j)+24#64) 8 = true
  visit_access : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    RecordAccess l code (nodes_recordCall initial.pc s)
  visit_host : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.ARM64.VisitHost (visitLayout l i j x) (nodes_recordCall initial.pc s) c.image parsed)
  known_read : ∀ s, Reached c (.body .known) s →
    Inv l i d code initial .known s →
    s.mem.canRead (requestPtr l i + 138#64) 1 = true
  hasTotal_read : ∀ s, Reached c (.body .known) s →
    Inv l i d code initial .known s →
    s.mem.canRead (requestPtr l i + 138#64) 1 = true
  setLimit_write : ∀ s, Reached c (.body .setLimit) s →
    Inv l i d code initial .setLimit s →
    s.mem.canWrite (requestPtr l i+138#64) 1 = true
  increase_read : ∀ s, Reached c (.body .increase) s →
    Inv l i d code initial .increase s →
    s.mem.canRead (requestPtr l i + 137#64) 1 = true
  increase_write : ∀ s, Reached c (.body .increase) s →
    Inv l i d code initial .increase s →
    s.mem.canWrite (requestPtr l i + 137#64) 1 = true
  retire_host : ∀ s, Reached c .retire s →
    Inv l i d code initial .retire s →
    RequestEnd.ARM64.PongHost (c.retire s (request_endCall initial.pc s))
  extend_read : ∀ s, Reached c (.body .extend) s →
    Inv l i d code initial .extend s →
    s.mem.canRead (l.scratch.base+24#64) 8 = true
  extend_write : ∀ s, Reached c (.body .extend) s →
    Inv l i d code initial .extend s →
    s.mem.canWrite (requestPtr l i + 128#64) 8 = true

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv l i d code initial) := by
  have o := h.origin
  intro phase op next edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | leave =>
    exact leave_rule o w (h.guard _ _ before) (h.leave_read _ before w)
  | idSize ok =>
    exact idSize_rule o ok w (h.guard _ _ before) (h.idSize_read _ before w)
  | badId bad =>
    exact badId_rule o bad w (h.guard _ _ before) (h.badId_read _ before w)
  | totalTest ok =>
    exact totalTest_rule o ok w (h.guard _ _ before)
  | invalidTotal bad =>
    exact invalidTotal_rule o bad w (h.guard _ _ before)
  | matchTest ok =>
    exact matchTest_rule o ok w (h.guard _ _ before)
  | noRequest bad =>
    exact noRequest_rule o bad w (h.guard _ _ before)
  | saveCount =>
    exact saveCount_rule o w (h.guard _ _ before)
  | totalField =>
    exact totalField_rule o w (h.guard _ _ before) (h.totalField_host _ before w)
  | totalItem =>
    exact totalItem_rule o w (h.guard _ _ before) (h.totalItem_host _ before w)
  | loadId =>
    exact loadId_rule o w (h.guard _ _ before) (h.loadId_host _ before w)
  | identify =>
    exact identify_rule o w (h.guard _ _ before) (h.identify_host _ before w)
  | recordsField =>
    exact recordsField_rule o w (h.guard _ _ before) (h.recordsField_host _ before w)
  | present ok =>
    exact present_rule o ok w (h.guard _ _ before)
  | missing bad =>
    exact missing_rule o bad w (h.guard _ _ before)
  | kind ok =>
    exact kind_rule o ok w (h.guard _ _ before) (h.kind_read _ before w)
  | notList bad =>
    exact notList_rule o bad w (h.guard _ _ before) (h.notList_read _ before w)
  | saveRoot =>
    exact saveRoot_rule w
  | select ok =>
    have result := select_rule (c := c) o w (h.guard _ _ before) (h.select_read _ before w)
    rw [if_pos ok] at result
    exact result
  | notLookup bad =>
    have result := select_rule (c := c) o w (h.guard _ _ before) (h.select_read _ before w)
    rw [if_neg bad] at result
    exact result
  | activate =>
    exact activate_rule o w (h.guard _ _ before) (h.activate_indexRead _ before w) (h.activate_stateRead _ before w) (h.activate_flagRead _ before w)
  | prepare =>
    exact prepare_rule o h.rows w (h.guard _ _ before) (h.prepare_read _ before w) (h.prepare_readCount _ before w)
  | inspect j x hit =>
    exact inspect_rule o hit w (h.guard _ _ before)
  | finished =>
    exact finished_rule o w (h.guard _ _ before)
  | again j =>
    exact again_rule o w (h.guard _ _ before)
  | advance j x hit =>
    exact advance_rule o hit w (h.guard _ _ before) (h.advance_read j x _ before w)
  | visit j x hit =>
    exact visit_rule o hit w (h.guard _ _ before) (h.visit_access j x _ before w) (h.visit_host j x _ before w)
  | known test =>
    exact known_rule o test w (h.guard _ _ before) (h.known_read _ before w)
  | hasTotal test =>
    exact hasTotal_rule o test w (h.guard _ _ before) (h.hasTotal_read _ before w)
  | setLimit =>
    exact setLimit_rule o w (h.guard _ _ before) (h.setLimit_write _ before w)
  | increase ok =>
    have result := increase_rule (c := c) o w (h.guard _ _ before) (h.increase_read _ before w) (h.increase_write _ before w)
    rw [if_pos ok] at result
    exact result
  | complete bad =>
    have result := increase_rule (c := c) o w (h.guard _ _ before) (h.increase_read _ before w) (h.increase_write _ before w)
    rw [if_neg bad] at result
    exact result
  | retire =>
    exact retire_rule o w (h.guard _ _ before) (h.retire_host _ before w)
  | afterEnd =>
    exact afterEnd_rule o w (h.guard _ _ before)
  | extend =>
    exact extend_rule o w (h.guard _ _ before) (h.extend_read _ before w) (h.extend_write _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i) initial es t ∧
      Returned initial t ∧ Result l i d code initial.mem t.mem :=
  h.rules.complete (program_path i) rfl

end Discv5.OnNodes.ARM64
