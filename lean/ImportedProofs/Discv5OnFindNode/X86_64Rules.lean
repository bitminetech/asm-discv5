import ImportedProofs.Discv5OnFindNode.X86_64Ends
import ImportedProofs.Discv5OnFindNode.X86_64Respond
import ImportedProofs.Discv5OnFindNode.X86_64Test
import ImportedProofs.Discv5OnFindNode.X86_64LoopTests
import ImportedProofs.Discv5OnFindNode.X86_64TableTests
import ImportedProofs.Discv5OnFindNode.X86_64Membership
import ImportedProofs.Discv5OnFindNode.X86_64Cycle
import ImportedProofs.Discv5OnFindNode.X86_64Filter
import ImportedProofs.Discv5OnFindNode.X86_64CheckKind
import ImportedProofs.Discv5OnFindNode.X86_64DupRule
import ImportedProofs.Discv5OnFindNode.X86_64ParseRule
import ImportedProofs.Discv5OnFindNode.X86_64Remote
import ImportedProofs.Discv5OnFindNode.X86_64Nested
import ImportedProofs.Discv5OnFindNode.X86_64Next
import ImportedProofs.Discv5OnFindNode.X86_64InsertRule
import ImportedProofs.Discv5OnFindNode.X86_64SelfRule
import ImportedProofs.Discv5OnFindNode.X86_64PutRule
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

structure Entry (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) : Prop where
  origin : Start l i d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  field_host : FieldMapping auth (msg_fieldCall initial.rip (frameState initial)) i.query code
  measure_host : ∀ s, Reached c .measure s →
    Inv l i d code initial .measure s →
    NodesPack.X86_64.FindHost code auth c.measure (nodes_packCall initial.rip s) 0
  send_host : ∀ s, Reached c .send s →
    Inv l i d code initial .send s →
    NodesPack.X86_64.FindHost code auth c.send (nodes_pack_4Call initial.rip s) 1
  item_host : ∀ (j : Nat) (ds : List Nat) (z : Item) s, Reached c (.item j z) s →
    Inv l i d code initial (.item j ds z) s →
    ItemUInt.X86_64.FindMapping (itemAuthority auth) (item_uintCall initial.rip (itemAddressState initial.rip (num (subtreeRecords z)) s)) code
  distance_host : ∀ (ds : List Nat) (n : Nat) (ys : List Selector) (dist : Nat) (j : Nat) s, Reached c (.distance j) s →
    Inv l i d code initial (.distance ds n ys dist j) s →
    LogDistance.X86_64.FindMapping (logAuthority auth) (log_distanceCall initial.rip (localIdentityState initial.rip l.state s)) code

theorem Entry.rules (h : Entry auth c) :
    Rules (Step c) (Audit auth c) (Edge i) (route i) initial (Inv l i d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | field =>
    change s = (frameState initial) at w
    subst s
    exact field_rule o (h.guard _ _ before) h.field_host
  | leave =>
    exact leave_rule o w (h.guard _ _ before)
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
    exact skip_rule o bad w (h.guard _ _ before)
  | member ds n ys dist j ok =>
    exact member_rule o ok w (h.guard _ _ before)
  | stale ds n ys dist j bad =>
    exact stale_rule o bad w (h.guard _ _ before)
  | live ds n ys dist j ok =>
    exact live_rule o ok w (h.guard _ _ before)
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
    exact wrong_rule o b hit w (h.guard _ _ before)
  | list xs hit =>
    exact list_rule o xs hit w (h.guard _ _ before)
  | duplicate j ds v n same =>
    exact duplicate_rule o same w (h.guard _ _ before)
  | other j ds v n diff =>
    exact other_rule o diff w (h.guard _ _ before)
  | parse xs ok =>
    exact parse_rule o ok w (h.guard _ _ before)
  | remote ds n ys dist =>
    exact remote_rule o w (h.guard _ _ before)
  | item j ds z child =>
    exact item_rule o w (h.guard _ _ before) (h.item_host j ds z _ before w)
  | distance ds n ys dist j =>
    exact distance_rule o w (h.guard _ _ before) (h.distance_host ds n ys dist j _ before w)
  | zero ds n ys zero =>
    exact zero_rule o zero w (h.guard _ _ before)
  | positive ds n ys dist hit pos =>
    exact positive_rule o hit pos w (h.guard _ _ before)
  | insert j ds v ok =>
    exact insert_rule o ok w (h.guard _ _ before)
  | self ds n ys =>
    exact self_rule o w (h.guard _ _ before)
  | put ds n ys dist j =>
    exact put_rule o w (h.guard _ _ before)

theorem Entry.complete (h : Entry auth c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit auth c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l i d (byteView initial.mem) (byteView t.mem) :=
  h.rules.complete (program_path h.origin.before.well) rfl

end Discv5.OnFindNode.X86_64
