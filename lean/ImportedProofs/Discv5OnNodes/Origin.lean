import ImportedProofs.Discv5OnNodes.Loop

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnPong (itemsArea table_in unchanged_scratch)
open LookupAdvance (Unchanged)
open PacketEncode (SameBytes)
open Arm64 (Memory)

structure Origin (l : Layout) (i : Input) (m n : Memory) : Prop where
  slot : SameBytes m n (record l (indexOf i))
  items : SameBytes m n (itemsArea l)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {j : Nat} {x : Item}

theorem Origin.initial (v : l.Valid d) (sel : Selected i) (same : Unchanged l m n) :
    Origin l i m n :=
  ⟨(same.state v).inside (record_inside v sel.index),
    (unchanged_scratch same v).inside (table_in v)⟩

theorem Origin.trans (h : Origin l i m n) (g : Origin l i n t) : Origin l i m t :=
  ⟨⟨h.slot.1,fun q a => (g.slot.2 q a).trans (h.slot.2 q a)⟩,
    ⟨h.items.1,fun q a => (g.items.2 q a).trans (h.items.2 q a)⟩⟩

theorem Origin.below (h : Origin l i m n) (v : l.Valid d) (sel : Selected i)
    (same : Unchanged l n t) : Origin l i m t :=
  h.trans (.initial v sel same)

theorem Origin.visit (h : Origin l i m n) (v : (visitLayout l i j x).Valid)
    (same : Stable (visitLayout l i j x) n t) : Origin l i m t :=
  h.trans ⟨same.request v,same.items v⟩

theorem Origin.offset (h : Origin l i m n) (v : (visitLayout l i j x).Valid) :
    n.read64 ((visitLayout l i j x).item.base+8#64) =
      m.read64 ((visitLayout l i j x).item.base+8#64) := by
  have cell : SameBytes m n (asRegion (visitLayout l i j x).item) :=
    h.items.inside (NodesRecord.Layout.item_inside v)
  exact cell.word 8 (by change 8+8 ≤ 32; decide)

end Discv5.OnNodes
