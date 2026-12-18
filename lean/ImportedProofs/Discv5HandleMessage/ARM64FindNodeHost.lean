import Equal.Discv5OnFindNodeARM64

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
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : State}
variable {d : SendMessage.Input}
variable {c : Driver l i d code initial}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (c : Driver l i d code initial) : Prop where
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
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
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

theorem message_entry (host : MessageHost c)
    (origin : Start l i d code initial) :
    Boundary c := by
  exact ⟨⟨origin,host.guard,host.field_host,host.leave_read,host.measure_host,host.send_host,host.skip_read,host.member_read,host.stale_read,host.live_read,host.wrong_read,host.list_read,host.duplicate_read,host.other_read,host.parse_headerRead,host.parse_spanRead,host.remote_read,host.item_read,host.item_host,host.distance_read,host.distance_host,host.zero_read,host.positive_read,host.insert_write,host.self_write,host.put_write⟩,host.fetch,host.data⟩

end Discv5.OnFindNode.ARM64
