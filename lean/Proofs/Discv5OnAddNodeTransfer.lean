import Proofs.Discv5OnAddNodeStore

namespace Discv5.OnAddNode
open Discv5.Baseline

variable {l : Layout} {m n : Bytes}

theorem EventBytes.preserve (h : EventBytes l m) (v : l.Valid)
    (same : ∀ a, l.event.Contains a → n a = m a) : EventBytes l n := by
  apply Eq.trans _ h
  apply List.map_congr_left
  intro i hi
  apply same
  apply (Layout.event_payload v).2
  have bound : i < l.payload.size := List.mem_range.mp hi
  rw [Region.Contains,window_base (Layout.event_payload v).1 bound]
  omega

theorem Header.preserve (h : Header l m) (v : l.Valid)
    (same : ∀ a, l.record.Contains a → n a = m a) : Header l n := by
  have eq (i : Nat) (fit : i < 24) : recordView l n i = recordView l m i :=
    same _ (header_in_record v fit).1
  have word (i : Nat) (fit : i + 8 ≤ 24) : word64 (recordView l n) i = word64 (recordView l m) i := by
    unfold word64
    rw [eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega),
      eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  unfold Header
  rw [word 0 (by decide),word 8 (by decide),word 16 (by decide)]
  exact h

theorem Layout.admitted (v : l.Valid) (small : l.wire.size ≤ 300) : ¬300 < l.lengthWord.toNat := by
  rw [lengthWord,source_count v]
  exact Nat.not_lt.mpr small

theorem Layout.record_event (v : l.Valid) : l.record.Disjoint l.event :=
  fun a inside => v.workspaceEvent a ((record_inside v).2 a inside)

theorem Layout.record_stack (v : l.Valid) : l.record.Disjoint l.stack :=
  fun a inside => v.workspaceStack a ((record_inside v).2 a inside)

theorem Layout.savedSP (l : Layout) : l.saved.base - BitVec.ofNat 64 l.target.linkBytes = l.childSP := by
  change l.sp - BitVec.ofNat 64 l.target.localBytes - _ = _
  rw [Layout.childSP,BitVec.ofNat_add,BitVec.sub_sub]

end Discv5.OnAddNode
