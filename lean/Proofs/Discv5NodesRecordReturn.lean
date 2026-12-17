import Proofs.Discv5NodesRecordCapacity

namespace Discv5.NodesRecord
open Discv5.Baseline

/-- Preserve the original message and preorder descriptors across a record
    visit. The copied record, decoder work, decoded output and temporary
    node view are the only writable parts of the caller's workspace. -/
def WorkWrite (l : Layout) (a : Address) : Prop :=
  l.record.Contains a ∨ l.decoder.Contains a ∨ l.output.Contains a ∨ l.view.Contains a

/-- Routing may refresh its timer and node table. Only the selected
    lookup's counter and candidate array can change outside those areas. -/
def StateWrite (l : Layout) (a : Address) : Prop :=
  (OnAddNode.window l.state 168 8).Contains a ∨ l.table.Contains a ∨
  ∃ idx, l.lookupIndex = some idx ∧ (l.found.Contains a ∨ l.candidates.Contains a)

/-- Bytes outside both nested stack allowances and all potentially updated
    data regions. This includes the wrapper's own spill area. -/
structure Outside (l : Layout) (a : Address) : Prop where
  work : ¬ (l.workspace.Contains a ∧ WorkWrite l a)
  state : ¬ (l.stateRegion.Contains a ∧ StateWrite l a)
  actions : ¬ l.actions.Contains a
  decoder : ¬ l.childStack.Contains a
  link : ¬ l.link.Contains a

namespace Outside
variable {l : Layout} {a : Address}

theorem saved (v : l.Valid) (hit : l.saved.Contains a) : Outside l a := by
  obtain ⟨save,_,_,_,_,decoder,link⟩ := Layout.stack_partition v
  have k := save.2 a hit
  exact ⟨fun h => v.workspaceStack a h.1 k,fun h => v.stateStack a h.1 k,
    fun h => v.actionsStack a h k,fun h => decoder a h hit,fun h => link a h hit⟩

theorem external (v : l.Valid) (w : ¬l.workspace.Contains a) (s : ¬l.stateRegion.Contains a)
    (update : ¬l.actions.Contains a) (k : ¬l.stack.Contains a) : Outside l a :=
  ⟨fun h => w h.1,fun h => s h.1,update,fun h => k ((Layout.stack_partition v).2.2.1.2 a h),
    fun h => k ((Layout.stack_partition v).2.1.2 a h)⟩

theorem record (h : Outside l a) (v : l.Valid) : ¬l.record.Contains a :=
  fun x => h.work ⟨(Layout.record_inside v).2 a x,.inl x⟩

theorem scratch (h : Outside l a) (v : l.Valid) : ¬l.decoder.Contains a :=
  fun x => h.work ⟨(Layout.decoder_inside v).2 a x,.inr (.inl x)⟩

theorem output (h : Outside l a) (v : l.Valid) : ¬l.output.Contains a :=
  fun x => h.work ⟨(Layout.output_inside v).2 a x,.inr (.inr (.inl x))⟩

theorem view (h : Outside l a) (v : l.Valid) : ¬l.view.Contains a :=
  fun x => h.work ⟨(Layout.view_inside v).2 a x,.inr (.inr (.inr x))⟩

theorem node (h : Outside l a) (v : l.Valid) : ¬(OnAddNode.belowSP l.childSP l.target.nodeBytes).Contains a :=
  fun x => h.decoder ((Layout.stack_partition v).2.2.2.1.2 a x)

end Outside
end Discv5.NodesRecord
