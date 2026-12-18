import Equal.Discv5OnFindNodeX86_64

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
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : Cpu}
variable {auth : MsgFinish.X86_64.Authority}
variable {d : SendMessage.Input}
variable {c : Driver l i d code initial}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) : Prop where
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true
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
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

theorem message_entry (host : MessageHost auth c)
    (origin : Start l i d code initial) :
    Boundary auth c := by
  exact ⟨⟨origin,host.guard,host.field_host,host.measure_host,host.send_host,host.item_host,host.distance_host⟩,host.fetch,host.data⟩

end Discv5.OnFindNode.X86_64
