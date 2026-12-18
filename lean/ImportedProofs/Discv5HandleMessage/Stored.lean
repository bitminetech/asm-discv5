import ImportedProofs.Discv5HandleMessage.Recheck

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

open PacketEncode (SameBytes)
variable {n : Memory} {id : ByteArray} {d : SendMessage.Input}

theorem scratch_preserved (same : SameBytes m n l.scratch) (v : l.Valid d) :
    Preserved l m n := by
  constructor
  · intro k hk
    exact same.octet _ (by have := v.room; omega)
  · intro k hk
    have sub := items_inside v
    exact same.byte _ (sub.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      sub.1 k (by change k < 40984; omega)))

theorem scratch_id (same : SameBytes m n l.scratch) (v : l.Valid d)
    (len : Nat) (valid : len ≤ 8) :
    readBytes n (l.scratch.base+64) len = readBytes m (l.scratch.base+64) len := by
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro k hk _
  rw [readBytes_length] at hk
  rw [Reply.read_index n _ _ _ hk,Reply.read_index m _ _ _ hk]
  have eq := same.octet (64+k) (by have := v.room; omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq

structure Stored (l : Layout) (m : Memory) (body id : ByteArray) (xs : List Item) : Prop where
  small : id.size ≤ 8
  identifier : OnTalkReq.Parsed m l (nativeBytes id)
  padding : ∀ j, id.size ≤ j → j < 8 → m.read8 (l.scratch.base+64+BitVec.ofNat 64 j) = 0#8
  reply : id.size = 8 → OnPong.readId l m = id.data.toList
  rows : ∃ rs, RLPDecode.reference .message body = .ok rs ∧
    Table l m rs body ∧ itemAt rs body 0 = .list (.bytes id :: xs)

theorem stored (v : l.Valid d) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (h : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: xs))
    (same : SameBytes (store l m id) n l.scratch) : Stored l n body id xs := by
  have before := stored_talk l m small
  refine ⟨small,⟨?_,?_⟩,?_,?_,rs,parsed,
    (h.after_store small).keep (scratch_preserved same v),root⟩
  · have eq := same.word 72 (by have := v.room; omega)
    exact (congrArg BitVec.toNat eq).trans before.size
  · exact (scratch_id same v _ (by rwa [native_size])).trans before.bytes
  · intro k low high
    have eq := same.octet (64+k) (by have := v.room; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq.trans (store_padding l m id low high)
  · intro full
    rw [OnPong.readId,scratch_id same v 8 (by decide)]
    exact stored_reply l m full

namespace Stored
variable (h : Stored l m body id xs)
include h

theorem preserve (v : l.Valid d) (same : SameBytes m n l.scratch) :
    Stored l n body id xs := by
  obtain ⟨rs,parsed,data,root⟩ := h.rows
  refine ⟨h.small,⟨?_,?_⟩,?_,?_,rs,parsed,data.keep (scratch_preserved same v),root⟩
  · exact (congrArg BitVec.toNat (same.word 72 (by have := v.room; omega))).trans h.identifier.size
  · exact (scratch_id same v _ (by rw [native_size]; exact h.small)).trans h.identifier.bytes
  · intro k low high
    have eq := same.octet (64+k) (by have := v.room; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq.trans (h.padding k low high)
  · intro full
    rw [OnPong.readId,scratch_id same v 8 (by decide)]
    exact h.reply full

theorem ping {r : OnPing.Request} (eq : r.id = nativeBytes id) :
    OnPing.Parsed m l r ∧ OnPing.Table.Decoded m l ⟨24,.bytes id :: xs⟩ := by
  obtain ⟨rs,_,data,root⟩ := h.rows
  obtain ⟨kind,items,_⟩ := nested data.well data.well.nonempty root
  refine ⟨⟨?_,?_⟩,items ▸ data.layout kind⟩
  · rw [eq]; exact h.identifier.size
  · rw [eq]; exact h.identifier.bytes

theorem pong : OnPong.Decoded m l (table (.bytes id :: xs)) := by
  obtain ⟨rs,_,data,root⟩ := h.rows
  exact data.pong root

theorem find : OnFindNode.Decoded m l (query (.bytes id :: xs)) := by
  obtain ⟨rs,_,data,root⟩ := h.rows
  exact data.find root

end Stored
end Discv5.HandleMessage
