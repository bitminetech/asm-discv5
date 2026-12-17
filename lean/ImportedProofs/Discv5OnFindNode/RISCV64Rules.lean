import ImportedProofs.Discv5OnFindNode.RISCV64Ends
import ImportedProofs.Discv5OnFindNode.RISCV64Respond
import ImportedProofs.Discv5OnFindNode.RISCV64Test
import ImportedProofs.Discv5OnFindNode.RISCV64LoopTests
import ImportedProofs.Discv5OnFindNode.RISCV64TableTests
import ImportedProofs.Discv5OnFindNode.RISCV64Membership
import ImportedProofs.Discv5OnFindNode.RISCV64Cycle
import ImportedProofs.Discv5OnFindNode.RISCV64Filter
import ImportedProofs.Discv5OnFindNode.RISCV64CheckKind
import ImportedProofs.Discv5OnFindNode.RISCV64DupRule
import ImportedProofs.Discv5OnFindNode.RISCV64ParseRule
import ImportedProofs.Discv5OnFindNode.RISCV64Remote
import ImportedProofs.Discv5OnFindNode.RISCV64Nested
import ImportedProofs.Discv5OnFindNode.RISCV64Next
import ImportedProofs.Discv5OnFindNode.RISCV64InsertRule
import ImportedProofs.Discv5OnFindNode.RISCV64SelfRule
import ImportedProofs.Discv5OnFindNode.RISCV64PutRule
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

structure Entry (c : Driver p base l i d code initial) : Prop where
  origin : Start p base l i d code initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  field_host : FieldMapping p (msg_fieldCall (pushState p initial base 13) base l.scratch.base) i.query code
  leave_platform : ∀ s, Reached c (.body .leave) s →
    Inv p base l i d code initial .leave s →
    ExitPlatform p initial s base
  measure_host : ∀ s, Reached c .measure s →
    Inv p base l i d code initial .measure s →
    NodesPack.RISCV64.FindHost code (childPC base .nodes_pack) c.measure (nodes_packCall s base l.scratch.base (measure l i).hi) 0
  send_host : ∀ s, Reached c .send s →
    Inv p base l i d code initial .send s →
    NodesPack.RISCV64.FindHost code (childPC base .nodes_pack) c.send (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi) 1
  skip_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.marker j)) s →
    Inv p base l i d code initial (.marker ds n ys dist j) s →
    ByteRead p (put s .nextPC (fallPC base 90)) (memberAt l j+104#64)
  member_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.marker j)) s →
    Inv p base l i d code initial (.marker ds n ys dist j) s →
    ByteRead p (put s .nextPC (fallPC base 90)) (memberAt l j+104#64)
  stale_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.live j)) s →
    Inv p base l i d code initial (.live ds n ys dist j) s →
    ByteRead p (put s .nextPC (fallPC base 93)) (memberAt l j+106#64)
  live_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.live j)) s →
    Inv p base l i d code initial (.live ds n ys dist j) s →
    ByteRead p (put s .nextPC (fallPC base 93)) (memberAt l j+106#64)
  wrong_read : ∀ s, Reached c (.body .kind) s →
    Inv p base l i d code initial .kind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (field l i.query+0#64)
  list_read : ∀ s, Reached c (.body .kind) s →
    Inv p base l i d code initial .kind s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (field l i.query+0#64)
  duplicate_read : ∀ (j : Nat) (ds : List Nat) (v : Word) (n : Nat) s, Reached c (.body (.compare n)) s →
    Inv p base l i d code initial (.compare j ds v n) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)
  other_read : ∀ (j : Nat) (ds : List Nat) (v : Word) (n : Nat) s, Reached c (.body (.compare n)) s →
    Inv p base l i d code initial (.compare j ds v n) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)
  parse_headerRead : ∀ s, Reached c (.body .parse) s →
    Inv p base l i d code initial .parse s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (header l+8#64)
  parse_spanRead : ∀ s, Reached c (.body .parse) s →
    Inv p base l i d code initial .parse s →
    ∀ u, Kept (listOriginState base l.scratch.base i.query.offset s) u → u.mem = (listOriginState base l.scratch.base i.query.offset s).mem → WordRead p u (field l i.query+24#64)
  remote_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) s, Reached c (.body .remote) s →
    Inv p base l i d code initial (.remote ds n ys dist) s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.scratch.base+8#64)
  item_read : ∀ (j : Nat) (ds : List Nat) (z : Item) s, Reached c (.item j z) s →
    Inv p base l i d code initial (.item j ds z) s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (location l i.query j+24#64)
  item_host : ∀ (j : Nat) (ds : List Nat) (z : Item) s, Reached c (.item j z) s →
    Inv p base l i d code initial (.item j ds z) s →
    ItemUInt.RISCV64.FindMapping (ReqidOut.RISCV64.layout p) (item_uintCall (itemAddressState base (num j) (OnFindNode.origin l i.query) (num (subtreeRecords z)) s) base l.scratch.base) (childPC base .item_uint) code
  distance_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.distance j) s →
    Inv p base l i d code initial (.distance ds n ys dist j) s →
    ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.scratch.base+8#64)
  distance_host : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.distance j) s →
    Inv p base l i d code initial (.distance ds n ys dist j) s →
    LogDistance.RISCV64.FindMapping (view p (log_distanceCall (localIdentityState base l.state s) base (memberAt l j))) (log_distanceCall (localIdentityState base l.state s) base (memberAt l j)) (childPC base .log_distance) code
  zero_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.next n)) s →
    Inv p base l i d code initial (.next ds n ys) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)
  positive_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.next n)) s →
    Inv p base l i d code initial (.next ds n ys) s →
    ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)
  insert_write : ∀ (j : Nat) (ds : List Nat) (v : Word) s, Reached c (.body (.insert ds.length)) s →
    Inv p base l i d code initial (.insert j ds v) s →
    Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) .nextPC (fallPC base 59)) (distances l ds.length) (p.physical (distances l ds.length))
  insert_map : ∀ (j : Nat) (ds : List Nat) (v : Word) s, Reached c (.body (.insert ds.length)) s →
    Inv p base l i d code initial (.insert j ds v) s →
    Contiguous p (distances l ds.length)
  insert_next : ∀ (j : Nat) (ds : List Nat) (v : Word) s, Reached c (.body (.insert ds.length)) s →
    Inv p base l i d code initial (.insert j ds v) s →
    Guard p base initial (storedWord p base 59 (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) (distances l ds.length) v)
  self_write : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.self ys.length)) s →
    Inv p base l i d code initial (.self ds n ys) s →
    Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (selfAddressState base l.scratch.base (num ys.length) s) .nextPC (fallPC base 80)) (selectorAt l ys.length) (p.physical (selectorAt l ys.length))
  self_map : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.self ys.length)) s →
    Inv p base l i d code initial (.self ds n ys) s →
    Contiguous p (selectorAt l ys.length)
  self_next : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.self ys.length)) s →
    Inv p base l i d code initial (.self ds n ys) s →
    Guard p base initial (storedWord p base 80 (selfAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) 0#64)
  put_write : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.put ys.length)) s →
    Inv p base l i d code initial (.put ds n ys dist j) s →
    Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (memberAddressState base l.scratch.base (num ys.length) s) .nextPC (fallPC base 105)) (selectorAt l ys.length) (p.physical (selectorAt l ys.length))
  put_map : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.put ys.length)) s →
    Inv p base l i d code initial (.put ds n ys dist j) s →
    Contiguous p (selectorAt l ys.length)
  put_next : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.put ys.length)) s →
    Inv p base l i d code initial (.put ds n ys dist j) s →
    Guard p base initial (storedWord p base 105 (memberAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) (memberAt l j))

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv p base l i d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | field =>
    change s = (pushState p initial base 13) at w
    subst s
    exact field_rule o (h.guard _ _ before) h.field_host
  | leave =>
    exact leave_rule o w (h.leave_platform _ before w)
  | measure =>
    exact measure_rule o w (h.guard _ _ before) (h.measure_host _ before w)
  | send =>
    exact send_rule o w (h.guard _ _ before) (h.send_host _ before w)
  | absent empty =>
    exact absent_rule o empty w (h.guard _ _ before)
  | present z hit =>
    exact present_rule o hit w (h.guard _ _ before)
  | invalid j ds z bad reject =>
    exact invalid_rule o bad reject w (h.guard _ _ before)
  | valid j ds z v ok =>
    exact valid_rule o ok w (h.guard _ _ before)
  | more j ds z child lt =>
    exact more_rule o child lt w (h.guard _ _ before)
  | collected ds ok =>
    exact collected_rule o ok w (h.guard _ _ before)
  | probe j ds v n lt =>
    exact probe_rule o lt w (h.guard _ _ before)
  | endProbe j ds v =>
    exact endProbe_rule o w (h.guard _ _ before)
  | results ds n ys lt =>
    exact results_rule o lt w (h.guard _ _ before)
  | exhausted ds ys ok =>
    exact exhausted_rule o ok w (h.guard _ _ before)
  | room ds n ys size =>
    exact room_rule o size w (h.guard _ _ before)
  | filled ds n ys size ok =>
    exact filled_rule o size ok w (h.guard _ _ before)
  | scan ds n ys dist j room =>
    exact scan_rule o dist j room w (h.guard _ _ before)
  | capped ds n ys dist j full =>
    exact capped_rule o dist j full w (h.guard _ _ before)
  | skip ds n ys dist j bad =>
    exact skip_rule o bad w (h.guard _ _ before) (h.skip_read ds n ys dist j _ before w)
  | member ds n ys dist j ok =>
    exact member_rule o ok w (h.guard _ _ before) (h.member_read ds n ys dist j _ before w)
  | stale ds n ys dist j bad =>
    exact stale_rule o bad w (h.guard _ _ before) (h.stale_read ds n ys dist j _ before w)
  | live ds n ys dist j ok =>
    exact live_rule o ok w (h.guard _ _ before) (h.live_read ds n ys dist j _ before w)
  | mismatch ds n ys dist j diff =>
    exact mismatch_rule o diff w (h.guard _ _ before)
  | matchId ds n ys dist j same =>
    exact matchId_rule o same w (h.guard _ _ before)
  | beginSelect ds =>
    exact beginSelect_rule o w (h.guard _ _ before)
  | done ds n ys =>
    exact done_rule o w (h.guard _ _ before)
  | last ds n ys dist j last =>
    exact last_rule o last w (h.guard _ _ before)
  | step ds n ys dist j more =>
    exact step_rule o more w (h.guard _ _ before)
  | high j ds v large =>
    exact high_rule o large w (h.guard _ _ before)
  | low j ds v small =>
    exact low_rule o small w (h.guard _ _ before)
  | full j ds v filled =>
    exact full_rule o filled w (h.guard _ _ before)
  | space j ds v room =>
    exact space_rule o room w (h.guard _ _ before)
  | advance j ds v n lt =>
    exact advance_rule o lt w (h.guard _ _ before)
  | wrong b hit =>
    exact wrong_rule o b hit w (h.guard _ _ before) (h.wrong_read _ before w)
  | list xs hit =>
    exact list_rule o xs hit w (h.guard _ _ before) (h.list_read _ before w)
  | duplicate j ds v n same =>
    exact duplicate_rule o same w (h.guard _ _ before) (h.duplicate_read j ds v n _ before w)
  | other j ds v n diff =>
    exact other_rule o diff w (h.guard _ _ before) (h.other_read j ds v n _ before w)
  | parse xs ok =>
    exact parse_rule o ok w (h.guard _ _ before) (h.parse_headerRead _ before w) (h.parse_spanRead _ before w)
  | remote ds n ys dist =>
    exact remote_rule o w (h.guard _ _ before) (h.remote_read ds n ys dist _ before w)
  | item j ds z child =>
    exact item_rule o w (h.guard _ _ before) (h.item_read j ds z _ before w) (h.item_host j ds z _ before w)
  | distance ds n ys dist j =>
    exact distance_rule o w (h.guard _ _ before) (h.distance_read ds n ys dist j _ before w) (h.distance_host ds n ys dist j _ before w)
  | zero ds n ys zero =>
    exact zero_rule o zero w (h.guard _ _ before) (h.zero_read ds n ys _ before w)
  | positive ds n ys dist hit pos =>
    exact positive_rule o hit pos w (h.guard _ _ before) (h.positive_read ds n ys _ before w)
  | insert j ds v ok =>
    exact insert_rule o ok w (h.guard _ _ before) (h.insert_write j ds v _ before w) (h.insert_map j ds v _ before w) (h.insert_next j ds v _ before w)
  | self ds n ys =>
    exact self_rule o w (h.guard _ _ before) (h.self_write ds n ys _ before w) (h.self_map ds n ys _ before w) (h.self_next ds n ys _ before w)
  | put ds n ys dist j =>
    exact put_rule o w (h.guard _ _ before) (h.put_write ds n ys dist j _ before w) (h.put_map ds n ys dist j _ before w) (h.put_next ds n ys dist j _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l i d (ramView p initial) (ramView p t) :=
  h.rules.complete (program_path h.origin.before.well) rfl

end Discv5.OnFindNode.RISCV64
