import Proofs.Discv5NodesRecordInsertLoan

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Inside window_inside window_base)

structure QueueReady (l : Layout) (m : OnAddNode.Reader) : Prop where
  fits : Action.bufferHeader + usedAt l m ≤ l.actions.size
  aligned : usedAt l m % 8 = 0

namespace Layout
variable {l : Layout} (v : l.Valid)
include v

theorem emit_extent : l.workspace.base.toNat + 11016 ≤ 2^64 ∧ l.workspace.base.toNat + 24 ≤ 2^64 := by
  have room := v.workspaceRoom
  have valid := v.workspaceValid
  unfold Region.Valid at valid
  omega

theorem queue_ptr : Inside ⟨l.workspace.base+16#64,8⟩ l.workspace :=
  window_inside v.workspaceValid (by have := v.workspaceRoom; omega) (by have := v.workspaceRoom; omega)

theorem queue_alignment : (l.workspace.base+16#64).toNat % 8 = 0 := by
  have eq := window_base v.workspaceValid (off := 16) (by have := v.workspaceRoom; omega)
  change (l.workspace.base+16#64).toNat = _ at eq
  rw [eq]
  have := v.workspaceAligned
  omega

theorem queue_size : Inside ⟨l.actions.base,8⟩ l.actions := by
  simpa [OnAddNode.window] using window_inside v.actionsValid (off := 0) (n := 8)
    (by have := v.actionsRoom; omega) (by have := v.actionsRoom; omega)

theorem emit_header : Inside ⟨l.record.base+8#64,16⟩ l.workspace :=
  (window_inside (record_inside v).1 (off := 8) (n := 16)
    (by change 8 < 328; decide) (by change 8 + 16 ≤ 328; decide)).trans (record_inside v)

theorem emit_offset : Inside ⟨l.record.base+8#64,8⟩ l.workspace :=
  (window_inside (record_inside v).1 (off := 8) (n := 8)
    (by change 8 < 328; decide) (by change 8 + 8 ≤ 328; decide)).trans (record_inside v)

theorem emit_length : Inside ⟨l.record.base+16#64,8⟩ l.workspace :=
  (window_inside (record_inside v).1 (off := 16) (n := 8)
    (by change 16 < 328; decide) (by change 16 + 8 ≤ 328; decide)).trans (record_inside v)

theorem emit_stable {r : Region} (region : Inside r l.workspace ∨ r = l.link ∨
    (r.Disjoint l.childStack ∧ r.Disjoint l.actions)) :
    r.Disjoint l.childStack ∧ r.Disjoint l.actions := by
  rcases region with w|rfl|other
  · exact ⟨fun a h k => v.workspaceStack a (w.2 a h) ((stack_partition v).2.2.1.2 a k),
      fun a h => v.workspaceActions a (w.2 a h)⟩
  · exact ⟨fun a h k => (stack_partition v).2.2.2.2.1 a k h,
      fun a h k => v.actionsStack a k ((stack_partition v).2.1.2 a h)⟩
  · exact other

theorem emit_separation {r : Region} (region : r = l.actions ∨ r.Disjoint l.childStack) :
    r.Disjoint l.childStack := by
  rcases region with rfl|other
  · exact fun a h k => v.actionsStack a h ((stack_partition v).2.2.1.2 a k)
  · exact other

end Layout
end Discv5.NodesRecord
