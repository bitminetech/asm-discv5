import Proofs.Discv5OnAddNodeTransfer

namespace Discv5.OnAddNode

open Discv5.Baseline

variable {l : Layout} {m n : Bytes}

theorem RecordAt.preserve (raw : RecordAt (recordView l m) l.wire) (v : l.Valid)
    (small : l.wire.size ≤ 300) (same : ∀ a, l.record.Contains a → n a = m a) :
    RecordAt (recordView l n) l.wire := by
  have first := Header.preserve (l := l) (m := m) ⟨raw.capacity,raw.offset,raw.count⟩ v same
  refine ⟨first.1,first.2.1,first.2.2,?_⟩
  intro i hi
  have bound : i < l.wire.size := by rw [Array.length_toList] at hi; exact hi
  have fit : 24+i < l.record.size := by change 24+i < 328; omega
  have inside : l.record.Contains (l.record.base + BitVec.ofNat 64 (24+i)) := by
    rw [Region.Contains,window_base (Layout.record_inside v).1 fit]
    omega
  exact (same _ inside).trans (raw.payload i hi)

theorem Layout.decoder_header (v : l.Valid) {i : Nat} (hi : i < 8) :
    l.decoder.Contains (l.decoder.base + BitVec.ofNat 64 i) := by
  have fit : i < l.decoder.size := by change i < 10240; omega
  rw [Region.Contains,window_base (decoder_inside v).1 fit]
  omega

theorem Layout.record_decoder (v : l.Valid) : l.record.Disjoint l.decoder :=
  (workspace_separation v).2.2.2.2.2

theorem Layout.decoder_stack (v : l.Valid) : l.decoder.Disjoint l.stack :=
  fun a inside => v.workspaceStack a ((decoder_inside v).2 a inside)

theorem Layout.record_link (v : l.Valid) : l.record.Disjoint l.link :=
  fun a inside hit => record_stack v a inside ((stack_partition v).2.1.2 a hit)

theorem Layout.decoder_link (v : l.Valid) : l.decoder.Disjoint l.link :=
  fun a inside hit => decoder_stack v a inside ((stack_partition v).2.1.2 a hit)

end Discv5.OnAddNode
