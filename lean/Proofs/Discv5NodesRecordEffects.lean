import Proofs.Discv5NodesRecordResident

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader window_base)

variable {l : Layout} {d : Descriptor l} {r : ENRDecode.CheckedRecord}
  {dec : OnAddNode.Decompress} {ver : OnAddNode.Verify}
  {f : Field} {m n z : Reader}

structure StageEffect (l : Layout) (f : Field) (m n : Reader) : Prop where
  data : FieldWritten l f m.byte n.byte
  frame : ∀ a, l.workspace.Contains a → ¬(f.dest l).Contains a → n.byte a = m.byte a

theorem StageEffect.from_link (v : l.Valid)
    (written : FieldWritten l f z.byte n.byte)
    (source : ∀ a, l.workspace.Contains a → z.byte a = m.byte a)
    (frame : ∀ a, ¬(f.dest l).Contains a → n.byte a = z.byte a) :
    StageEffect l f m n := by
  refine ⟨Eq.trans written ?_, fun a hit safe => (frame a safe).trans (source a hit)⟩
  apply List.map_congr_left
  intro i hi
  have inside := f.source_inside v
  have fit : i < (f.source l).size := List.mem_range.mp hi
  apply source
  apply (Layout.output_inside v).2
  apply inside.2
  rw [Region.Contains,window_base inside.1 fit]
  omega

theorem StageEffect.resident (e : StageEffect l f m n) (v : l.Valid)
    (ok : OnAddNode.selected dec ver d.wire = some r) (before : Resident d r m.byte) :
    Resident d r n.byte :=
  before.staged v (OnAddNode.valid_length ok).2 (accepted_key ok)
    (fun a hit safe => e.frame a hit (fun h => safe ((f.dest_inside v).2 a h)))

theorem StageEffect.end_bytes (e : StageEffect l f m n) (v : l.Valid)
    (a : Address) (hit : l.endpointBuffer.Contains a) : n.byte a = m.byte a :=
  e.frame a ((Layout.endpoint_output v).2 a hit) (fun h => f.endpoint_safe v a h hit)

theorem StageEffect.endpoint (e : StageEffect l f m n) (v : l.Valid) :
    n.endpoint l.endpointBuffer.base = m.endpoint l.endpointBuffer.base :=
  (same_region (m := n) (n := m) (Layout.endpoint v).1 (e.end_bytes v)).endpoint

theorem StageEffect.peer (first : StageEffect l .identifier m n)
    (second : StageEffect l .key n z) (v : l.Valid)
    (decoded : DecodedAt l m.byte r) (size : r.publicKey.size = 33)
    (ep : m.endpoint l.endpointBuffer.base = (endpointOf r).2) : StagedPeer l z r :=
  StagedPeer.of_copies (src := m) (mid := n) (second := n) v decoded size ep first.data second.data
    (fun a hit => second.frame a ((Layout.view_inside v).2 a hit))
    (fun a hit => first.frame a ((Layout.output_inside v).2 a hit)
      (fun h => Layout.output_view v a hit ((Field.identifier.dest_inside v).2 a h)))
    (fun a hit => (second.end_bytes v a hit).trans (first.end_bytes v a hit))

end Discv5.NodesRecord
