import Proofs.Discv5NodesRecordWidth
import Proofs.Discv5NodesRecordGuard

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (window_base)
open EthLib.Serialization.Rlp (Item)

def total (n : Address) : Address := n + BitVec.ofNat 64 (prefixWidth n)

structure Descriptor (l : Layout) where
  items : List Item
  descriptor : l.descriptor = .list items
  length : Address
  payload : Nat
  view : ListView items length
  located : Located l view payload

variable {l : Layout}

theorem Descriptor.list_tag (d : Descriptor l) : l.tag = 2#64 := by
  rw [Layout.tag,d.descriptor]
  rfl

theorem Descriptor.size (d : Descriptor l) (v : l.Valid) :
    (total d.length).toNat = (d.view.header ++ d.view.payload).size :=
  (d.located.count v).1.trans (d.located.count v).2

theorem Descriptor.oversized (d : Descriptor l) (v : l.Valid)
    (large : 300 < (total d.length).toNat) :
    ∀ dec ver input, reference dec ver input l.descriptor = ignored input := by
  rw [d.size v,d.view.size] at large
  rw [d.descriptor]
  exact fun dec ver input => skip_long dec ver input d.view large

theorem Descriptor.fits (d : Descriptor l) (v : l.Valid)
    (small : (total d.length).toNat ≤ 300) :
    0 < (d.view.header ++ d.view.payload).size ∧
    (d.view.header ++ d.view.payload).size ≤ 300 ∧
    OnAddNode.Inside (source l d.payload d.length) l.message ∧
    OnAddNode.Inside (OnAddNode.window l.record.base 24 (total d.length).toNat) l.record := by
  refine ⟨?_,(d.size v) ▸ small,d.located.grant v,Layout.record_data v small⟩
  rw [d.view.size]
  have := (width_bounds d.length).1
  omega

theorem Layout.item_word {offset : Nat} (v : l.Valid) (bound : offset + 8 ≤ 32) :
    (l.item.base + BitVec.ofNat 64 offset).toNat = l.item.base.toNat + offset ∧
    ∀ j < 8, l.item.Contains (l.item.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
  have valid := (Layout.item_inside v).1
  have base := window_base valid (off := offset) (by change offset < 32; omega)
  refine ⟨base,?_⟩
  intro j hj
  have hi : offset + j < l.item.size := by change _ < 32; omega
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Region.Contains,window_base valid hi]
  omega

theorem Layout.item_length {i : Nat} (v : l.Valid) (hi : i < 8) :
    l.workspace.Contains (l.item.base + 16#64 + BitVec.ofNat 64 i) :=
  (items_inside v).2 _ ((item_inside v).2 _ ((item_word v (offset := 16) (by decide)).2 i hi))

end Discv5.NodesRecord
