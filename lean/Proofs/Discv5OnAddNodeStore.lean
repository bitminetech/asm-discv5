import Proofs.Discv5OnAddNodePayload
import Proofs.Discv5OnAddNodeGuard

namespace Discv5.OnAddNode

open Discv5.Baseline

/-- Effect of one naturally aligned word store within the record. Physical
aliasing needs to be excluded only for bytes in the granted extent here. -/
structure Stored (l : Layout) (before after : Bytes) (off : Nat) (value : Address) : Prop where
  valueAt : word64 (recordView l after) off = value
  unchanged : ∀ j < 24, j < off ∨ off + 8 ≤ j → recordView l after j = recordView l before j

variable {l : Layout} {m a b c : Bytes} {off : Nat} {value : Address}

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

theorem stored_header (count : Stored l m a 16 l.lengthWord)
    (capacity : Stored l a b 0 328#64) (offset : Stored l b c 8 24#64) :
    Header l c := by
  refine ⟨(offset.preserved 0 (by decide) (by decide)).trans capacity.valueAt,offset.valueAt,?_⟩
  exact (offset.preserved 16 (by decide) (by decide)).trans
    ((capacity.preserved 16 (by decide) (by decide)).trans count.valueAt)

theorem store_apart {base : Address} {i j : Nat} (fit : off+8 ≤ 24) (first : i < 8)
    (second : j < 24) (apart : j < off ∨ off+8 ≤ j) :
    base + BitVec.ofNat 64 j ≠ base + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
  intro eq
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have words := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (by omega)] at words
  omega

theorem store_inside (v : l.Valid) {i : Nat} (fit : off+8 ≤ 24) (hi : i < 8) :
    l.record.Contains (l.record.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (header_in_record v (by omega)).1

end Discv5.OnAddNode
