import Models.Discv5NodesRecordLayout
import Proofs.Discv5OnAddNodeLayout

namespace Discv5.NodesRecord.Layout
open Discv5.Baseline
open Discv5.OnAddNode (Inside window window_base window_inside ends_before)

variable {l : Layout} (v : l.Valid)
include v

theorem context_inside : Inside l.context l.workspace := by
  simpa [window, context] using window_inside v.workspaceValid (off := 0) (n := 32)
    (by have := v.workspaceRoom; omega) (by have := v.workspaceRoom; omega)

theorem output_inside : Inside l.output l.workspace := by
  have room := v.workspaceRoom
  exact window_inside v.workspaceValid (by omega) (by omega)

theorem message_inside : Inside l.message l.workspace := by
  have room := v.workspaceRoom
  have bound := v.messageRoom
  exact window_inside v.workspaceValid (by omega) (by omega)

theorem record_inside : Inside l.record l.workspace := by
  have room := v.workspaceRoom
  exact window_inside v.workspaceValid (by omega) (by omega)

theorem view_inside : Inside l.view l.workspace := by
  have room := v.workspaceRoom
  exact window_inside v.workspaceValid (by omega) (by omega)

theorem decoder_inside : Inside l.decoder l.workspace := by
  have room := v.workspaceRoom
  exact window_inside v.workspaceValid (by omega) (by omega)

theorem items_inside : Inside l.items l.workspace := by
  have room := v.workspaceRoom
  exact window_inside v.workspaceValid (by omega) (by omega)

theorem item_inside : Inside l.item l.items :=
  window_inside (items_inside v).1 (by have := v.itemRoom; omega) v.itemRoom

theorem aligned :
    l.output.base.toNat % 8 = 0 ∧
    l.message.base.toNat % 8 = 0 ∧
    l.record.base.toNat % 8 = 0 ∧
    l.view.base.toNat % 8 = 0 ∧
    l.decoder.base.toNat % 8 = 0 ∧
    l.items.base.toNat % 8 = 0 := by
  have room := v.workspaceRoom
  have align := v.workspaceAligned
  unfold output message record view decoder items window
  simp only [window_base v.workspaceValid (off := 2264) (by omega),
      window_base v.workspaceValid (off := 9408) (by omega),
      window_base v.workspaceValid (off := 10688) (by omega),
      window_base v.workspaceValid (off := 13168) (by omega),
      window_base v.workspaceValid (off := 13536) (by omega),
      window_base v.workspaceValid (off := 23776) (by omega)]
  omega

theorem item_aligned : l.item.base.toNat % 8 = 0 := by
  have start := (aligned v).2.2.2.2.2
  have offset := v.itemAligned
  have bound := v.itemRoom
  rw [item,window,window_base (items_inside v).1 (off := l.itemOffset) (by omega)]
  omega

theorem partition :
    l.context.Disjoint l.output ∧
    l.context.Disjoint l.message ∧
    l.context.Disjoint l.record ∧
    l.context.Disjoint l.view ∧
    l.context.Disjoint l.decoder ∧
    l.context.Disjoint l.items ∧
    l.output.Disjoint l.message ∧
    l.output.Disjoint l.record ∧
    l.output.Disjoint l.view ∧
    l.output.Disjoint l.decoder ∧
    l.output.Disjoint l.items ∧
    l.message.Disjoint l.record ∧
    l.message.Disjoint l.view ∧
    l.message.Disjoint l.decoder ∧
    l.message.Disjoint l.items ∧
    l.record.Disjoint l.view ∧
    l.record.Disjoint l.decoder ∧
    l.record.Disjoint l.items ∧
    l.view.Disjoint l.decoder ∧
    l.view.Disjoint l.items ∧
    l.decoder.Disjoint l.items := by
  have room := v.workspaceRoom
  have messageRoom := v.messageRoom
  unfold context output message record view decoder items window
  refine ⟨ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_,
    ends_before ?_⟩
  all_goals
    simp only [window_base v.workspaceValid (off := 2264) (by omega),
      window_base v.workspaceValid (off := 9408) (by omega),
      window_base v.workspaceValid (off := 10688) (by omega),
      window_base v.workspaceValid (off := 13168) (by omega),
      window_base v.workspaceValid (off := 13536) (by omega),
      window_base v.workspaceValid (off := 23776) (by omega)]
    omega

theorem record_data {n : Nat} (small : n ≤ 300) : Inside (window l.record.base 24 n) l.record :=
  window_inside (record_inside v).1 (by change 24 < 328; decide) (by change 24 + n ≤ 328; omega)

theorem endpoint : Inside (window l.view.base 72 32) l.view :=
  window_inside (view_inside v).1 (by change 72 < 104; decide) (by change 72 + 32 ≤ 104; decide)

end Discv5.NodesRecord.Layout
