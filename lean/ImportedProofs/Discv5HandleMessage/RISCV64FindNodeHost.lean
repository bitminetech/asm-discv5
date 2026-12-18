import Equal.Discv5OnFindNodeRISCV64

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
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : Machine}
variable {p : Placement} {base : Address}
variable {d : SendMessage.Input}
variable {c : Driver p base l i d code initial}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (c : Driver p base l i d code initial) : Prop where
  image : ∀ q, (callerCode base).Contains q → code q
  envelope : Bounds l code
  unique : Reply.RISCV64.Unique p l (reserve l code)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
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
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

theorem message_entry (host : MessageHost c)
    (origin : Start p base l i d code initial) :
    Boundary c := by
  exact ⟨⟨origin,host.guard,host.field_host,host.leave_platform,host.measure_host,host.send_host,host.skip_read,host.member_read,host.stale_read,host.live_read,host.wrong_read,host.list_read,host.duplicate_read,host.other_read,host.parse_headerRead,host.parse_spanRead,host.remote_read,host.item_read,host.item_host,host.distance_read,host.distance_host,host.zero_read,host.positive_read,host.insert_write,host.insert_map,host.insert_next,host.self_write,host.self_map,host.self_next,host.put_write,host.put_map,host.put_next⟩,host.fetch,host.data⟩

end Discv5.OnFindNode.RISCV64
