import ImportedProofs.Discv5OnFindNode.ARM64Ends
import ImportedProofs.Discv5OnFindNode.ARM64Respond
import ImportedProofs.Discv5OnFindNode.ARM64Test
import ImportedProofs.Discv5OnFindNode.ARM64LoopTests
import ImportedProofs.Discv5OnFindNode.ARM64TableTests
import ImportedProofs.Discv5OnFindNode.ARM64Membership
import ImportedProofs.Discv5OnFindNode.ARM64Cycle
import ImportedProofs.Discv5OnFindNode.ARM64Filter
import ImportedProofs.Discv5OnFindNode.ARM64CheckKind
import ImportedProofs.Discv5OnFindNode.ARM64DupRule
import ImportedProofs.Discv5OnFindNode.ARM64ParseRule
import ImportedProofs.Discv5OnFindNode.ARM64Remote
import ImportedProofs.Discv5OnFindNode.ARM64Nested
import ImportedProofs.Discv5OnFindNode.ARM64Next
import ImportedProofs.Discv5OnFindNode.ARM64InsertRule
import ImportedProofs.Discv5OnFindNode.ARM64SelfRule
import ImportedProofs.Discv5OnFindNode.ARM64PutRule
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

structure Entry (c : Driver l i d code initial) : Prop where
  origin : Start l i d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  field_host : FieldMapping (msg_fieldCall initial.pc (pushed initial 6)) i.query code
  leave_read : ∀ s, Reached c (.body .leave) s →
    Inv l i d code initial .leave s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  measure_host : ∀ s, Reached c .measure s →
    Inv l i d code initial .measure s →
    NodesPack.ARM64.FindHost code c.measure (nodes_packCall initial.pc s) 0
  send_host : ∀ s, Reached c .send s →
    Inv l i d code initial .send s →
    NodesPack.ARM64.FindHost code c.send (nodes_pack_4Call initial.pc s) 1
  skip_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.marker j)) s →
    Inv l i d code initial (.marker ds n ys dist j) s →
    s.mem.canRead (memberAt l j+104) 1 = true
  member_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.marker j)) s →
    Inv l i d code initial (.marker ds n ys dist j) s →
    s.mem.canRead (memberAt l j+104) 1 = true
  stale_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.live j)) s →
    Inv l i d code initial (.live ds n ys dist j) s →
    s.mem.canRead (memberAt l j+106) 1 = true
  live_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.live j)) s →
    Inv l i d code initial (.live ds n ys dist j) s →
    s.mem.canRead (memberAt l j+106) 1 = true
  wrong_read : ∀ s, Reached c (.body .kind) s →
    Inv l i d code initial .kind s →
    s.mem.canRead (field l i.query) 8 = true
  list_read : ∀ s, Reached c (.body .kind) s →
    Inv l i d code initial .kind s →
    s.mem.canRead (field l i.query) 8 = true
  duplicate_read : ∀ (j : Nat) (ds : List Nat) (v : Word) (n : Nat) s, Reached c (.body (.compare n)) s →
    Inv l i d code initial (.compare j ds v n) s →
    s.mem.canRead (distances l n) 8 = true
  other_read : ∀ (j : Nat) (ds : List Nat) (v : Word) (n : Nat) s, Reached c (.body (.compare n)) s →
    Inv l i d code initial (.compare j ds v n) s →
    s.mem.canRead (distances l n) 8 = true
  parse_headerRead : ∀ s, Reached c (.body .parse) s →
    Inv l i d code initial .parse s →
    s.mem.canRead (header l+8#64) 8 = true
  parse_spanRead : ∀ s, Reached c (.body .parse) s →
    Inv l i d code initial .parse s →
    (listOriginState initial.pc i.query.offset s).mem.canRead (field l i.query+24#64) 8 = true
  remote_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) s, Reached c (.body .remote) s →
    Inv l i d code initial (.remote ds n ys dist) s →
    s.mem.canRead (l.scratch.base+8#64) 8 = true
  item_read : ∀ (j : Nat) (ds : List Nat) (z : Item) s, Reached c (.item j z) s →
    Inv l i d code initial (.item j ds z) s →
    s.mem.canRead (location l i.query j+24#64) 8 = true
  item_host : ∀ (j : Nat) (ds : List Nat) (z : Item) s, Reached c (.item j z) s →
    Inv l i d code initial (.item j ds z) s →
    ItemUInt.ARM64.FindMapping (item_uintCall initial.pc (itemAddressState initial.pc (num (subtreeRecords z)) s)) code
  distance_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.distance j) s →
    Inv l i d code initial (.distance ds n ys dist j) s →
    s.mem.canRead (l.scratch.base+8#64) 8 = true
  distance_host : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.distance j) s →
    Inv l i d code initial (.distance ds n ys dist j) s →
    LogDistance.ARM64.FindMapping (log_distanceCall initial.pc (localIdentityState initial.pc l.state s)) code
  zero_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.next n)) s →
    Inv l i d code initial (.next ds n ys) s →
    s.mem.canRead (distances l n) 8 = true
  positive_read : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.next n)) s →
    Inv l i d code initial (.next ds n ys) s →
    s.mem.canRead (distances l n) 8 = true
  insert_write : ∀ (j : Nat) (ds : List Nat) (v : Word) s, Reached c (.body (.insert ds.length)) s →
    Inv l i d code initial (.insert j ds v) s →
    s.mem.canWrite (distances l ds.length) 8 = true
  self_write : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) s, Reached c (.body (.self ys.length)) s →
    Inv l i d code initial (.self ds n ys) s →
    s.mem.canWrite (selectorAt l ys.length) 8 = true
  put_write : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.body (.put ys.length)) s →
    Inv l i d code initial (.put ds n ys dist j) s →
    s.mem.canWrite (selectorAt l ys.length) 8 = true

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv l i d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | field =>
    change s = (pushed initial 6) at w
    subst s
    exact field_rule o (h.guard _ _ before) h.field_host
  | leave =>
    exact leave_rule o w (h.guard _ _ before) (h.leave_read _ before w)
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
    exact insert_rule o ok w (h.guard _ _ before) (h.insert_write j ds v _ before w)
  | self ds n ys =>
    exact self_rule o w (h.guard _ _ before) (h.self_write ds n ys _ before w)
  | put ds n ys dist j =>
    exact put_rule o w (h.guard _ _ before) (h.put_write ds n ys dist j _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l i d initial.mem t.mem :=
  h.rules.complete (program_path h.origin.before.well) rfl

end Discv5.OnFindNode.ARM64
