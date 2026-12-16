import Proofs.Discv5NodesRecordCapacity

namespace Discv5.NodesRecord.Layout
open Discv5.Baseline
open Discv5.OnAddNode (Inside window window_inside window_base)

def endpointFields (l : Layout) := window l.output.base 80 48
def endpointBuffer (l : Layout) := window l.view.base 72 32

theorem endpoint_base (l : Layout) : l.endpointBuffer.base = l.workspace.base + 13240#64 := by
  unfold endpointBuffer view window
  rw [BitVec.add_assoc,← BitVec.ofNat_add]

variable {l : Layout} (v : l.Valid)
include v

theorem endpoint_source : (Region.mk l.output.base 128).Valid := by
  have valid := (output_inside v).1
  change l.output.base.toNat + 3208 ≤ 2^64 at valid
  change l.output.base.toNat + 128 ≤ 2^64
  omega

theorem endpoint_fields : Inside l.endpointFields l.output :=
  window_inside (output_inside v).1 (by change 80 < 3208; decide) (by change 80+48 ≤ 3208; decide)

theorem output_view : l.output.Disjoint l.view := (partition v).2.2.2.2.2.2.2.2.1

theorem endpoint_input : Inside l.endpointFields l.workspace :=
  (endpoint_fields v).trans (output_inside v)

theorem endpoint_output : Inside l.endpointBuffer l.workspace :=
  (endpoint v).trans (view_inside v)

theorem endpoint_apart : l.endpointFields.Disjoint l.endpointBuffer :=
  (endpoint_fields v).apart (endpoint v) (output_view v)

theorem endpoint_alignment : l.endpointBuffer.base.toNat % 8 = 0 := by
  have room := v.workspaceRoom
  have aligned := v.workspaceAligned
  rw [endpoint_base]
  change (l.workspace.base + BitVec.ofNat 64 13240).toNat % 8 = 0
  rw [window_base v.workspaceValid (by omega)]
  omega

theorem endpoint_port {i : Nat} (hi : i < 8) :
    l.endpointBuffer.Contains (l.endpointBuffer.base + BitVec.ofNat 64 i) := by
  have fit : i < l.endpointBuffer.size := by change i < 32; omega
  rw [Region.Contains,window_base (endpoint_output v).1 fit]
  omega

end Discv5.NodesRecord.Layout
