import ImportedProofs.Discv5HandleMessage.Transport

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}


open RequestDispatch (Core record)
open OnPong (bytesAt)
variable {id : ByteArray} {d : SendMessage.Input} {n : Memory} {sp : Word}

/-- The node and request tables are caller state. All message-specific
    fields and both sender identities are obtained from the incoming packet. -/
structure Directory where
  requests : Nat → RequestMatch.Slot
  peers : Nat → RequestEnd.Peer
  stored : Nat → Word
  detail : Nat → OnNodes.Slot
  active : Fin 4 → Word
  routing : OnFindNode.Table
  record : OnFindNode.Selector → Item
  encoding : OnFindNode.Selector → ByteArray

def pingInput (l : Layout) (m : Memory) (d : SendMessage.Input) (id : ByteArray) : OnPing.Request :=
  ⟨nativeBytes id,m.read64 (l.state+104),d.destination⟩

def pongInput (l : Layout) (m : Memory) (b : Directory) (id : ByteArray)
    (xs : List Item) : OnPong.Input :=
  ⟨table (.bytes id :: xs),id.data.toList,bytesAt m (l.scratch.base+176),
    bytesAt m (l.scratch.base+32),b.requests,b.peers,b.stored⟩

def findInput (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List Item) : OnFindNode.Input :=
  ⟨query (.bytes id :: xs),b.routing,nativeBytes id,d.destination,b.record,b.encoding⟩

def nodesInput (l : Layout) (m : Memory) (d : SendMessage.Input) (b : Directory)
    (id : ByteArray) (xs : List Item) : OnNodes.Input :=
  ⟨table (.bytes id :: xs),id.data.toList,bytesAt m (l.scratch.base+176),
    bytesAt m (l.scratch.base+32),b.requests,b.detail,
    fun k => if h : k < 4 then b.active ⟨k,h⟩ else 0,d.now⟩

variable {b : Directory} {target : Handler}

theorem nodes_index (k : Nat)
    (picked : OnNodes.selected (nodesInput l m d b id xs) = some k) : k < 4 := by
  let i := nodesInput l m d b id xs
  change OnNodes.selected i = some k at picked
  unfold OnNodes.selected OnNodes.selectLookup at picked
  split at picked
  · rename_i h
    have live := h.2
    cases Option.some.inj picked
    by_contra no
    apply live
    exact dif_neg no
  · contradiction

def Needs (l : Layout) (m : Memory) (d : SendMessage.Input) (b : Directory)
    (id : ByteArray) (xs : List Item) : Handler → Prop
  | .ping => Reply.Before m l d ∧ OnPing.Source m l (pingInput l m d id)
  | .pong => Core m l d ∧ OnPong.Routing l (pongInput l m b id xs) d m
  | .findNode =>
    let i := findInput d b id xs
    Reply.Before m l d ∧ OnFindNode.Routing l i m ∧
      ∀ x, OnFindNode.Recognized i x →
        (OnFindNode.record l i x).Canonical ∧ NodesSend.Borrow l m (OnFindNode.record l i x)
  | .nodes =>
    let i := nodesInput l m d b id xs
    Core m l d ∧ OnNodes.Routing l i m ∧
      (m.read8 ((record l (OnNodes.indexOf i)).base+136)).toNat ≤ 3 ∧
      OnNodes.BoundedRow l i m
  | .talkReq => Reply.Before m l d

def Supplied (l : Layout) (m n : Memory) (d : SendMessage.Input) (b : Directory)
    (id : ByteArray) (xs : List Item) : Handler → Prop
  | .ping =>
    let r := pingInput l m d id
    Reply.Before n l d ∧ OnPing.Source n l r ∧ OnPing.Parsed n l r ∧
      OnPing.Table.Incoming n l ⟨24,.bytes id :: xs⟩
  | .pong => OnPong.Supplied l (pongInput l m b id xs) d n
  | .findNode => OnFindNode.Supplied l (findInput d b id xs) d n
  | .nodes =>
    let i := nodesInput l m d b id xs
    OnNodes.Supplied l i d n ∧ OnNodes.Sources l i n
  | .talkReq => Reply.Before n l d ∧ OnTalkReq.Parsed n l (nativeBytes id)

theorem supply (v : l.Valid d) (reply : l.origin = .reply)
    (source : Needs l m d b id xs target) (held : Retained l m n)
    (data : Stored l n body id xs) : Supplied l m n d b id xs target := by
  cases target with
  | ping =>
    obtain ⟨before,src⟩ := source
    exact ⟨held.before v reply before,held.source src,
      (data.ping (r := pingInput l m d id) rfl).1,data.incoming⟩
  | pong =>
    obtain ⟨core,routing⟩ := source
    exact data.supply_pong (i := pongInput l m b id xs) v (held.core v core)
      rfl rfl (routing.keep v held.state) held.peer held.address
  | findNode =>
    obtain ⟨before,routing,records⟩ := source
    exact data.supply_find (i := findInput d b id xs) v (held.before v reply before)
      rfl rfl (routing.keep v held.state) rfl (fun x h => (records x h).1)
      (fun x h => (records x h).2.keep v (records x h).1 held.state)
  | nodes =>
    obtain ⟨core,routing,count,limit⟩ := source
    let i := nodesInput l m d b id xs
    refine data.supply_nodes (i := i) v (held.core v core) rfl rfl
      (routing.keep v held.state) held.peer held.address rfl ?_ (held.row_limit v nodes_index limit)
    rw [held.distances v i]
    exact count
  | talkReq => exact ⟨held.before v reply source,data.identifier⟩

end Discv5.HandleMessage
