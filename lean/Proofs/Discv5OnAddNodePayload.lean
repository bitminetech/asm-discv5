import Proofs.Discv5OnAddNodeAdmission
import Proofs.Discv5OnAddNodeLayout

namespace Discv5.OnAddNode

open Discv5.Baseline

abbrev Bytes := Address → BitVec 8

def observeBytes (m : Bytes) (a : Address) (n : Nat) :=
  (List.range n).map fun i => m (a + BitVec.ofNat 64 i)

def recordView (l : Layout) (m : Bytes) : Octets :=
  fun i => m (l.record.base + BitVec.ofNat 64 i)

def Header (l : Layout) (m : Bytes) : Prop :=
  word64 (recordView l m) 0 = 328#64 ∧ word64 (recordView l m) 8 = 24#64 ∧
    word64 (recordView l m) 16 = BitVec.ofNat 64 l.wire.size

def EventBytes (l : Layout) (m : Bytes) : Prop :=
  observeBytes m l.payload.base l.wire.size = l.wire.data.toList.map UInt8.toBitVec

theorem observe_succ (m : Bytes) (p : Address) (n : Nat) :
    observeBytes m p (n+1) = m p :: observeBytes m (p+1#64) n := by
  unfold observeBytes
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, BitVec.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, Nat.succ_eq_add_one,
    Nat.add_comm i 1, BitVec.ofNat_add]

variable {l : Layout} {m n : Bytes}

theorem record_offset (l : Layout) : l.recordData.base = l.record.base + 24#64 := by
  simp only [Layout.recordData, Layout.record, window, BitVec.ofNat_add, BitVec.add_assoc]

theorem header_in_record (v : l.Valid) {i : Nat} (fit : i < 24) :
    l.record.Contains (l.record.base + BitVec.ofNat 64 i) ∧
    ¬l.recordData.Contains (l.record.base + BitVec.ofNat 64 i) := by
  have valid := (Layout.record_inside v).1
  have width : l.record.size = 328 := rfl
  have base := window_base valid (off := 24) (by omega)
  have addr := window_base valid (off := i) (by omega)
  unfold Region.Contains
  rw [record_offset, addr]
  change (l.record.base + 24#64).toNat = _ at base
  omega

theorem header_frame (v : l.Valid) (initial : Header l m)
    (frame : ∀ a, l.record.Contains a → ¬l.recordData.Contains a → n a = m a) :
    Header l n := by
  have eq (i : Nat) (fit : i < 24) : recordView l n i = recordView l m i :=
    frame _ (header_in_record v fit).1 (header_in_record v fit).2
  have word (i : Nat) (fit : i+8 ≤ 24) : word64 (recordView l n) i = word64 (recordView l m) i := by
    unfold word64
    rw [eq _ (by omega), eq _ (by omega), eq _ (by omega), eq _ (by omega), eq _ (by omega),
      eq _ (by omega), eq _ (by omega), eq _ (by omega)]
  rw [Header, word 0 (by decide), word 8 (by decide), word 16 (by decide)]
  exact initial

theorem record_after_copy (v : l.Valid) (header : Header l m) (event : EventBytes l m)
    (frame : ∀ a, l.record.Contains a → ¬l.recordData.Contains a → n a = m a)
    (copy : observeBytes n l.recordData.base l.wire.size =
      observeBytes m l.payload.base l.wire.size) :
    RecordAt (recordView l n) l.wire := by
  obtain ⟨cap, off, count⟩ := header_frame v header frame
  refine ⟨cap, off, count, ?_⟩
  have payload := Slice.fromList (copy.trans event)
  intro i hi
  have b := payload i hi
  rw [Nat.zero_add, record_offset] at b
  simpa only [recordView, BitVec.ofNat_add, BitVec.add_assoc] using b

end Discv5.OnAddNode
