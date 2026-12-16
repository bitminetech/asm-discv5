import Proofs.Discv5OnAddNodeStore
import Proofs.Discv5NodesRecordList

namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (word64 Octets window_base)

def recordView (l : Layout) (m : OnAddNode.Bytes) : Octets :=
  fun i => m (l.record.base + BitVec.ofNat 64 i)

def Header (l : Layout) (m : OnAddNode.Bytes) (size : Address) : Prop :=
  word64 (recordView l m) 0 = 328#64 ∧ word64 (recordView l m) 8 = 24#64 ∧
    word64 (recordView l m) 16 = size

/-- Effect of one naturally aligned word store within the record. Physical
aliasing needs to be excluded only for bytes in the granted extent here. -/
structure Stored (l : Layout) (before after : OnAddNode.Bytes) (off : Nat) (value : Address) : Prop where
  valueAt : word64 (recordView l after) off = value
  unchanged : ∀ j < 24, j < off ∨ off + 8 ≤ j → recordView l after j = recordView l before j

variable {l : Layout} {m a b c : OnAddNode.Bytes} {off : Nat} {value : Address}

theorem Stored.preserved (h : Stored l a b off value)
    (k : Nat) (bound : k + 8 ≤ 24) (apart : k + 8 ≤ off ∨ off + 8 ≤ k) :
    word64 (recordView l b) k = word64 (recordView l a) k := by
  have eq (j : Nat) (lo : k ≤ j) (hi : j < k+8) :
      recordView l b j = recordView l a j := h.unchanged j (by omega) (by omega)
  unfold word64
  rw [eq _ (by omega) (by omega), eq _ (by omega) (by omega),
    eq _ (by omega) (by omega), eq _ (by omega) (by omega),
    eq _ (by omega) (by omega), eq _ (by omega) (by omega),
    eq _ (by omega) (by omega), eq _ (by omega) (by omega)]

theorem stored_header {size : Address} (count : Stored l m a 16 size)
    (capacity : Stored l a b 0 328#64) (offset : Stored l b c 8 24#64) :
    Header l c size := by
  refine ⟨(offset.preserved 0 (by decide) (by decide)).trans capacity.valueAt,offset.valueAt,?_⟩
  exact (offset.preserved 16 (by decide) (by decide)).trans
    ((capacity.preserved 16 (by decide) (by decide)).trans count.valueAt)

theorem record_byte (v : l.Valid) {i : Nat} (hi : i < 24) :
    l.record.Contains (l.record.base + BitVec.ofNat 64 i) := by
  have fit : i < l.record.size := by change i < 328; omega
  rw [Region.Contains, window_base (Layout.record_inside v).1 fit]
  omega

theorem store_inside (v : l.Valid) {i : Nat} (fit : off+8 ≤ 24) (hi : i < 8) :
    l.record.Contains (l.record.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact record_byte v (by omega)

end Discv5.NodesRecord
