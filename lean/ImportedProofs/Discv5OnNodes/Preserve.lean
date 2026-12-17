import ImportedProofs.Discv5OnNodes.Sources

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open Arm64 (Memory)
open PacketEncode (SameBytes)
open OnPong (itemsArea table_in reserve Bounds unchanged_scratch)
open LookupAdvance (Unchanged lookupArea lookup_inside)
open SendMessage.Layout (atOffset)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {x : Item} {j : Nat} {code : Word → Prop}

def ShapeFits (l : Layout) (i : Input) :=
  ∀ j x, Child i.query j x → (visitLayout l i j x).Valid

theorem Selected.geometry (sel : Selected i) (g : Bounds l code)
    (v : Space l d (reserve l code)) (h : Supplied l i d m) : ShapeFits l i :=
  fun _ _ child => visit_valid g v h sel child

theorem Sources.preserve (h : Sources l i m) (geom : ShapeFits l i)
    (slot : SameBytes m n (record l (indexOf i))) (limit : BoundedRow l i n)
    (items : SameBytes m n (itemsArea l))
    (message : SameBytes m n (atOffset l.scratch 9408 1280)) :
    Sources l i n := by
  refine ⟨?_,limit,?_,?_⟩
  · change (n.read8 ((record l (indexOf i)).base+136#64)).toNat ≤ 3
    rw [slot.octet 136 (by change 136 < 152; decide)]
    exact h.request
  · intro k y child
    obtain ⟨p,fields⟩ := h.fields _ _ child
    exact ⟨p,fields.preserve (geom k y child) items (fun a hit => message.2 a hit)⟩
  · intro k y child
    let layout := visitLayout l i k y
    have cell : SameBytes m n (asRegion layout.item) :=
      items.inside (NodesRecord.Layout.item_inside (geom k y child))
    have same := cell.word 24 (by change 24+8 ≤ 32; decide)
    simp only [asRegion,layout,item_addr] at same
    exact same.trans (h.spans k y child)

theorem Sources.stable (h : Sources l i m) (geom : ShapeFits l i)
    (child : Child i.query j x) (same : Stable (visitLayout l i j x) m n)
    (limit : BoundedRow l i n) : Sources l i n := by
  have v := geom _ _ child
  refine h.preserve geom (same.request v) limit (same.items v) ?_
  exact ⟨(NodesRecord.Layout.message_inside v).1,fun a hit => same a (message_safe v hit)⟩

theorem Sources.keep (h : Sources l i m) (geom : ShapeFits l i)
    (v : l.Valid d) (sel : Selected i) (r : Routing l i t) (same : Unchanged l m n) :
    Sources l i n := by
  have work := unchanged_scratch same v
  have state := same.state v
  refine h.preserve geom (state.inside (record_inside v sel.index)) ?_
    (work.inside (table_in v)) (work.inside (SendMessage.offset_within v.scratch.1
      (by have := v.room; omega) (by decide)))
  intro k ok
  let idx : Fin 4 := ⟨k,(sel.lookup_valid r ok).1⟩
  have eq : lookupAddr l i = (lookupArea l idx).base := by rw [lookupAddr,ok]; rfl
  have bound := h.limit k ok
  rw [eq] at bound ⊢
  change (n.read64 ((lookupArea l idx).base+48#64)).toNat ≤ 16
  rw [(state.inside (lookup_inside v idx)).word 48 (by change 48+8 ≤ 1848; decide)]
  exact bound

end Discv5.OnNodes
