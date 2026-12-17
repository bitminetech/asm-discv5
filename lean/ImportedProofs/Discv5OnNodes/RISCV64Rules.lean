import ImportedProofs.Discv5OnNodes.RISCV64Activate
import ImportedProofs.Discv5OnNodes.RISCV64Prepare

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

open LookupAdvance (lookupArea)

structure Entry (c : Driver p base l i d code initial) : Prop where
  origin : Start p base l i d code initial
  rows : InputRows l i p initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  region : Guard p base initial (pushState p initial base 13)
  leave_platform : ∀ s, Reached c (.body .leave) s →
    Inv p base l i d code initial .leave s →
    ExitPlatform p initial s base
  idSize_read : ∀ s, Reached c (.body .idSize) s →
    Inv p base l i d code initial .idSize s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)
  badId_read : ∀ s, Reached c (.body .idSize) s →
    Inv p base l i d code initial .idSize s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)
  totalField_host : ∀ s, Reached c .totalField s →
    Inv p base l i d code initial .totalField s →
    FieldMapping p (msg_fieldCall s base) i.query code
  totalItem_host : ∀ s, Reached c .totalItem s →
    Inv p base l i d code initial .totalItem s →
    ItemUInt.RISCV64.NodesMapping (copyPlacement p) (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv p base l i d code initial .loadId s →
    LoadBE.RISCV64.NodesHost (view p (load_beCall s base l.scratch.base)) (load_beCall s base l.scratch.base) (childPC base .load_be) code
  identify_host : ∀ s, Reached c .identify s →
    Inv p base l i d code initial .identify s →
    RequestMatch.RISCV64.NodesHost code p (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match)
  recordsField_host : ∀ s, Reached c .recordsField s →
    Inv p base l i d code initial .recordsField s →
    FieldMapping p (msg_field_2Call s base l.scratch.base) i.query code
  kind_read : ∀ s, Reached c (.body .kind) s →
    Inv p base l i d code initial .kind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((field l i.query 2)+0#64)
  notList_read : ∀ s, Reached c (.body .kind) s →
    Inv p base l i d code initial .kind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((field l i.query 2)+0#64)
  select_read : ∀ s, Reached c (.body .select) s →
    Inv p base l i d code initial .select s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 126#64)
  activate_indexRead : ∀ s, Reached c (.body .activate) s →
    Inv p base l i d code initial .activate s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i+127#64)
  activate_stateRead : ∀ s, Reached c (.body .activate) s →
    Inv p base l i d code initial .activate s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+8#64)
  activate_flagRead : ∀ s, Reached c (.body .activate) s →
    Inv p base l i d code initial .activate s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t
      ((lookupArea l (rowIndex i)).base+32#64)
  prepare_read : ∀ s, Reached c (.body .prepare) s →
    Inv p base l i d code initial .prepare s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (OnPong.header l+8#64)
  prepare_readCount : ∀ s, Reached c (.body .prepare) s →
    Inv p base l i d code initial .prepare s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (field l i.query 2+24#64)
  advance_read : ∀ j x s, Reached c (.body (.advance j)) s →
    Inv p base l i d code initial (.advance j x) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((OnPong.location l i.query j)+24#64)
  visit_access : ∀ j x s, Reached c (.visit j x) s →
    Inv p base l i d code initial (.visit j x) s →
    RecordAccess l code p (childPC base .nodes_record) (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i))
  visit_host : ∀ j x s, Reached c (.visit j x) s →
    Inv p base l i d code initial (.visit j x) s →
    ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.RISCV64.VisitHost (visitLayout l i j x) p (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) (childPC base .nodes_record) c.image parsed)
  known_read : ∀ s, Reached c (.body .known) s →
    Inv p base l i d code initial .known s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 138#64)
  hasTotal_read : ∀ s, Reached c (.body .known) s →
    Inv p base l i d code initial .known s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 138#64)
  setLimit_write : ∀ s, Reached c (.body .setLimit) s →
    Inv p base l i d code initial .setLimit s →
    ∀ t, Kept s t → t.mem = s.mem → ENREndpoint.RISCV64.OrdinaryWrite
      (put t .nextPC (fallPC base 101)) (requestPtr l i + 138#64) (p.physical (requestPtr l i + 138#64)) 1
  increase_read : ∀ s, Reached c (.body .increase) s →
    Inv p base l i d code initial .increase s →
    ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 137#64)
  increase_write : ∀ s, Reached c (.body .increase) s →
    Inv p base l i d code initial .increase s →
    ∀ t, Kept s t → t.mem = s.mem → ENREndpoint.RISCV64.OrdinaryWrite
      (put t .nextPC (fallPC base 104)) (requestPtr l i + 137#64) (p.physical (requestPtr l i + 137#64)) 1
  increase_after : ∀ s, Reached c (.body .increase) s →
    Inv p base l i d code initial .increase s →
    Guard p base initial (incremented p base l i s)
  retire_host : ∀ s, Reached c .retire s →
    Inv p base l i d code initial .retire s →
    RequestEnd.RISCV64.PongHost (c.retire s (request_endCall s base l.scratch.base (record l (indexOf i)).base))
  extend_read : ∀ s, Reached c (.body .extend) s →
    Inv p base l i d code initial .extend s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+24#64)
  extend_write : ∀ s, Reached c (.body .extend) s →
    Inv p base l i d code initial .extend s →
    ∀ t, Kept s t → t.mem = s.mem → Bucket.RISCV64.OrdinaryWordWrite
      (put t .nextPC (fallPC base 113)) (requestPtr l i + 128#64) (p.physical (requestPtr l i + 128#64))

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv p base l i d code initial) := by
  have o := h.origin
  intro phase op next edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o h.region
  | leave =>
    exact leave_rule o w (h.leave_platform _ before w)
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
    have result := increase_rule (c := c) o w (h.guard _ _ before) (h.increase_read _ before w) (h.increase_write _ before w) (h.increase_after _ before w)
    rw [if_pos ok] at result
    exact result
  | complete bad =>
    have result := increase_rule (c := c) o w (h.guard _ _ before) (h.increase_read _ before w) (h.increase_write _ before w) (h.increase_after _ before w)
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
      Returned initial t ∧ Result l i d code (ramView p initial) (ramView p t) :=
  h.rules.complete (program_path i) rfl

end Discv5.OnNodes.RISCV64
