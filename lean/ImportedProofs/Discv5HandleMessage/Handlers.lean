import ImportedProofs.Discv5HandleMessage.Nodes
import ImportedProofs.Discv5OnFindNode.InputAt
import ImportedProofs.Discv5HandleMessage.Stored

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

variable {id : ByteArray} {d : SendMessage.Input}

theorem Table.find_bound (h : Table l m rs body) (root : itemAt rs body 0 = .list xs)
    (ys : List Item) (hit : OnFindNode.operands (query xs) = some ys) (x : Item) (mem : x ∈ ys) :
    (OnFindNode.describe x).payload.length ≤ 1280 := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  have member : OnFindNode.Child (query xs)
      (OnFindNode.first (query xs) + 1 + childrenRecords left) x :=
    ⟨left,right,hit,rfl⟩
  obtain ⟨inside,eq⟩ := h.find_child root member
  have bound := (h.describe inside).1
  rw [eq] at bound
  cases x <;> exact bound

namespace Stored
variable (h : Stored l m body id xs)
include h

theorem reply_id {bytes : List UInt8} (eq : bytes = id.data.toList) :
    (m.read64 (l.scratch.base+72)).toNat = bytes.length ∧
    bytes.length ≤ 8 ∧ (bytes.length = 8 → OnPong.readId l m = bytes) := by
  subst bytes
  have len : id.data.toList.length = id.size := Array.length_toList
  rw [len]
  exact ⟨h.identifier.size.trans (native_size id),h.small,h.reply⟩

theorem supply_pong {i : OnPong.Input}
    (v : l.Valid d) (core : RequestDispatch.Core m l d)
    (request : i.query = table (.bytes id :: xs)) (bytes : i.id = id.data.toList)
    (routing : OnPong.Routing l i d m)
    (sender : OnPong.SameId (OnPong.bytesAt m (l.scratch.base+176)) i.sender)
    (source : OnPong.SameId (OnPong.bytesAt m (l.scratch.base+32)) i.source) :
    OnPong.Supplied l i d m := by
  obtain ⟨len,small,full⟩ := h.reply_id bytes
  exact ⟨v,core,request.symm ▸ h.pong,routing,len,small,full,sender,source⟩

theorem supply_nodes {i : OnNodes.Input}
    (v : l.Valid d) (core : RequestDispatch.Core m l d)
    (request : i.query = table (.bytes id :: xs)) (bytes : i.id = id.data.toList)
    (routing : OnNodes.Routing l i m)
    (sender : OnPong.SameId (OnPong.bytesAt m (l.scratch.base+176)) i.sender)
    (source : OnPong.SameId (OnPong.bytesAt m (l.scratch.base+32)) i.source)
    (clock : d.now = i.now)
    (total : (m.read8 ((RequestDispatch.record l (OnNodes.indexOf i)).base+136)).toNat ≤ 3)
    (limit : OnNodes.BoundedRow l i m) :
    OnNodes.Supplied l i d m ∧ OnNodes.Sources l i m := by
  obtain ⟨len,small,full⟩ := h.reply_id bytes
  obtain ⟨rs,parsed,data,root⟩ := h.rows
  refine ⟨⟨v,core,?_,routing,len,small,full,sender,source,clock,?_⟩,
    data.nodes root request parsed total limit⟩
  · rw [request]; exact h.pong
  · rw [request]
    exact fun _ ok => data.entries_widths root ok

theorem supply_find {i : OnFindNode.Input}
    (v : l.Valid d) (before : Reply.Before m l d)
    (request : i.query = query (.bytes id :: xs)) (bytes : i.id = nativeBytes id)
    (routing : OnFindNode.Routing l i m) (destination : d.destination = i.source)
    (records : ∀ x, OnFindNode.Recognized i x → (OnFindNode.record l i x).Canonical)
    (borrow : ∀ x, OnFindNode.Recognized i x → NodesSend.Borrow l m (OnFindNode.record l i x)) :
    OnFindNode.Supplied l i d m := by
  obtain ⟨rs,_,data,root⟩ := h.rows
  refine ⟨v,⟨?_,records,?_⟩,?_,routing,destination,before,?_,borrow⟩
  · rw [bytes,native_size]; exact h.small
  · rw [request]; exact data.find_bound root
  · rw [request]; exact h.find
  · have eq : (OnFindNode.measure l i).id = nativeBytes id := bytes
    constructor <;> rw [eq]
    · exact h.identifier.size
    · exact h.identifier.bytes

end Stored
end Discv5.HandleMessage
