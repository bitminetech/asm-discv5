import ImportedProofs.Discv5OnNodes.X86_64Activate
import ImportedProofs.Discv5OnNodes.X86_64Spill
import ImportedProofs.Discv5OnNodes.X86_64Prepare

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

open LookupAdvance (lookupArea)

structure Entry (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) : Prop where
  origin : Start l i d code initial
  rows : InputRows l i initial
  guard : ∀ op s, Reached c op s → Guard initial s
  totalField_host : ∀ s, Reached c .totalField s →
    Inv l i d code initial .totalField s →
    FieldMapping auth (msg_fieldCall initial.rip s) i.query code
  totalItem_host : ∀ s, Reached c .totalItem s →
    Inv l i d code initial .totalItem s →
    ItemUInt.X86_64.NodesMapping (itemAuthority auth) (item_uintCall initial.rip s) code
  loadId_host : ∀ s, Reached c .loadId s →
    Inv l i d code initial .loadId s →
    LoadBE.X86_64.NodesHost (loadGrant auth) (load_beCall initial.rip s) code
  identify_host : ∀ s, Reached c .identify s →
    Inv l i d code initial .identify s →
    RequestMatch.X86_64.NodesHost code (matchGrant auth) (request_matchCall initial.rip s)
  recordsField_host : ∀ s, Reached c .recordsField s →
    Inv l i d code initial .recordsField s →
    FieldMapping auth (msg_field_2Call initial.rip s) i.query code
  visit_access : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    Nonempty (RecordAccess l code (nodes_recordCall initial.rip s))
  visit_host : ∀ j x s, Reached c (.visit j x) s →
    Inv l i d code initial (.visit j x) s →
    ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.X86_64.VisitHost (visitLayout l i j x) (nodes_recordCall initial.rip s) c.image parsed)
  retire_host : ∀ s, Reached c .retire s →
    Inv l i d code initial .retire s →
    RequestEnd.X86_64.PongHost auth (c.retire s (request_endCall initial.rip s))

theorem Entry.rules (h : Entry auth c) :
    Rules (Step c) (Audit auth c) (Edge i) (route i) initial (Inv l i d code initial) := by
  have o := h.origin
  intro phase op next edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | leave =>
    exact leave_rule o w (h.guard _ _ before)
  | idSize ok =>
    exact idSize_rule o ok w (h.guard _ _ before)
  | badId bad =>
    exact badId_rule o bad w (h.guard _ _ before)
  | totalTest ok =>
    exact totalTest_rule o ok w (h.guard _ _ before)
  | invalidTotal bad =>
    exact invalidTotal_rule o bad w (h.guard _ _ before)
  | matchTest ok =>
    exact matchTest_rule o ok w (h.guard _ _ before)
  | noRequest bad =>
    exact noRequest_rule o bad w (h.guard _ _ before)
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
    exact kind_rule o ok w (h.guard _ _ before)
  | notList bad =>
    exact notList_rule o bad w (h.guard _ _ before)
  | saveCount =>
    exact saveCount_rule o w (h.guard _ _ before)
  | saveRoot =>
    exact saveRoot_rule o w (h.guard _ _ before)
  | select ok =>
    have result := select_rule (c := c) (auth := auth) o w (h.guard _ _ before)
    rw [if_pos ok] at result
    exact result
  | notLookup bad =>
    have result := select_rule (c := c) (auth := auth) o w (h.guard _ _ before)
    rw [if_neg bad] at result
    exact result
  | activate =>
    exact activate_rule o w (h.guard _ _ before)
  | prepare =>
    exact prepare_rule o h.rows w (h.guard _ _ before)
  | inspect j x hit =>
    exact inspect_rule o hit w (h.guard _ _ before)
  | finished =>
    exact finished_rule o w (h.guard _ _ before)
  | again j =>
    exact again_rule o w (h.guard _ _ before)
  | advance j x hit =>
    exact advance_rule o hit w (h.guard _ _ before)
  | visit j x hit =>
    exact visit_rule o hit w (h.guard _ _ before) (Classical.choice (h.visit_access j x _ before w)) (h.visit_host j x _ before w)
  | known test =>
    exact known_rule o test w (h.guard _ _ before)
  | hasTotal test =>
    exact hasTotal_rule o test w (h.guard _ _ before)
  | setLimit =>
    exact setLimit_rule o w (h.guard _ _ before)
  | increase ok =>
    have result := increase_rule (c := c) (auth := auth) o w (h.guard _ _ before)
    rw [if_pos ok] at result
    exact result
  | complete bad =>
    have result := increase_rule (c := c) (auth := auth) o w (h.guard _ _ before)
    rw [if_neg bad] at result
    exact result
  | retire =>
    exact retire_rule o w (h.guard _ _ before) (h.retire_host _ before w)
  | afterEnd =>
    exact afterEnd_rule o w (h.guard _ _ before)
  | extend =>
    exact extend_rule o w (h.guard _ _ before)

theorem Entry.complete (h : Entry auth c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit auth c) (route i) initial es t ∧
      Returned initial t ∧ Result l i d code (byteView initial.mem) (byteView t.mem) :=
  h.rules.complete (program_path i) rfl

end Discv5.OnNodes.X86_64
