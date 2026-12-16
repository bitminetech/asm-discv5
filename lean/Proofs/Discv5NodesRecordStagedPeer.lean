import Proofs.Discv5NodesRecordDecision
namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (Reader Inside window_base)

variable {l : Layout} {m n : Reader} {r : ENRDecode.CheckedRecord}

theorem same_region {region : Region} (valid : region.Valid)
    (same : ∀ a, region.Contains a → m.byte a = n.byte a) :
    m.Same n region.base region.size := by
  intro i hi
  apply same
  rw [Region.Contains,window_base valid hi]
  omega

theorem StagedPeer.of_copies {src mid second out : Reader}
    (v : l.Valid) (decoded : DecodedAt l src.byte r)
    (size : r.publicKey.size = 33)
    (ep : src.endpoint l.endpointBuffer.base = (endpointOf r).2)
    (idCopy : FieldWritten l .identifier src.byte mid.byte)
    (keyCopy : FieldWritten l .key second.byte out.byte)
    (idFrame : ∀ a, l.view.Contains a → ¬(Field.key.dest l).Contains a → out.byte a = mid.byte a)
    (keyFrame : ∀ a, l.output.Contains a → second.byte a = src.byte a)
    (endpointFrame : ∀ a, l.endpointBuffer.Contains a → out.byte a = src.byte a) :
    StagedPeer l out r := by
  have original := staged_id decoded idCopy
  have view : FieldWritten l .key src.byte out.byte := by
    apply Eq.trans keyCopy
    apply List.map_congr_left
    intro i hi
    have inside := Field.key.source_inside v
    have fit : i < (Field.key.source l).size := List.mem_range.mp hi
    apply keyFrame
    apply inside.2
    rw [Region.Contains,window_base inside.1 fit]
    omega
  have endpoint := same_region (m := out) (n := src) (Layout.endpoint v).1 endpointFrame
  refine ⟨?_,staged_key decoded view size,endpoint.endpoint.trans ep⟩
  intro i hi
  have hit := Field.identifier.dest_byte v hi
  have safe := Field.key_safe v _ hit
  have same := idFrame _ (Field.identifier.view_byte v hi) safe
  rw [Field.id_dest] at same
  exact same.trans (original i hi)

theorem StagedPeer.preserve (v : l.Valid) (before : StagedPeer l n r)
    (frame : ∀ a, l.view.Contains a → m.byte a = n.byte a) : StagedPeer l m r := by
  have full : m.Same n l.view.base 104 := same_region (Layout.view_inside v).1 frame
  have ep : m.Same n l.endpointBuffer.base 32 := full.slice 72 32 (by decide)
  refine ⟨fun i hi => (full i (by omega)).trans (before.id i hi),?_,ep.endpoint.trans before.endpoint⟩
  rw [← before.key]
  apply List.map_congr_left
  intro i hi
  exact full.slice 32 33 (by decide) i (List.mem_range.mp hi)

end Discv5.NodesRecord
