import Proofs.Discv5NodesRecordStagedPeer
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader RecordAt Published window_base)

variable {l : Layout} {d : Descriptor l} {r : ENRDecode.CheckedRecord}
  {m n : OnAddNode.Bytes}

structure Resident {l : Layout} (d : Descriptor l) (r : ENRDecode.CheckedRecord)
    (m : OnAddNode.Bytes) : Prop where
  raw : RecordAt (recordView l m) d.wire
  pub : DecodedAt l m r

def ResidentByte (l : Layout) (a : Address) := l.record.Contains a ∨ l.output.Contains a

theorem ResidentByte.workspace {a : Address} (h : ResidentByte l a) (v : l.Valid) :
    l.workspace.Contains a :=
  h.elim ((Layout.record_inside v).2 a) ((Layout.output_inside v).2 a)

theorem ResidentByte.outside_view {a : Address} (h : ResidentByte l a) (v : l.Valid) :
    ¬l.view.Contains a := by
  have record : l.record.Disjoint l.view := (Layout.partition v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact h.elim (record a) (Layout.output_view v a)

theorem ResidentByte.outside_endpoint {a : Address} (h : ResidentByte l a) (v : l.Valid) :
    ¬l.endpointBuffer.Contains a := fun hit => h.outside_view v ((Layout.endpoint v).2 a hit)

theorem Resident.preserve (source : Resident d r m) (v : l.Valid)
    (small : d.wire.size ≤ 300) (size : r.publicKey.size = 33)
    (same : ∀ a, ResidentByte l a → n a = m a) : Resident d r n := by
  refine ⟨record_preserved source.raw v small (fun a hit => same a (.inl hit)),
    Published.preserve source.pub size ?_⟩
  intro i hi
  apply same
  right
  have fit : i < l.output.size := by change i < 3208; omega
  rw [Region.Contains,window_base (Layout.output_inside v).1 fit]
  omega

theorem Resident.staged (source : Resident d r m) (v : l.Valid)
    (small : d.wire.size ≤ 300) (size : r.publicKey.size = 33)
    (same : ∀ a, l.workspace.Contains a → ¬l.view.Contains a → n a = m a) :
    Resident d r n :=
  source.preserve v small size (fun a hit => same a (hit.workspace v) (hit.outside_view v))

end Discv5.NodesRecord
