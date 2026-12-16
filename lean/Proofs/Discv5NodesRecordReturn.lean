import Proofs.Discv5NodesRecordCapacity

namespace Discv5.NodesRecord
open Discv5.Baseline

/-- Bytes outside both nested stack allowances and all potentially updated
    data regions. This includes the wrapper's own spill area. -/
structure Outside (l : Layout) (a : Address) : Prop where
  work : ¬ l.workspace.Contains a
  state : ¬ l.stateRegion.Contains a
  actions : ¬ l.actions.Contains a
  decoder : ¬ l.childStack.Contains a
  link : ¬ l.link.Contains a

namespace Outside
variable {l : Layout} {a : Address}

theorem saved (v : l.Valid) (hit : l.saved.Contains a) : Outside l a := by
  obtain ⟨save,_,_,_,_,decoder,link⟩ := Layout.stack_partition v
  have k := save.2 a hit
  exact ⟨fun h => v.workspaceStack a h k,fun h => v.stateStack a h k,
    fun h => v.actionsStack a h k,fun h => decoder a h hit,fun h => link a h hit⟩

theorem external (v : l.Valid) (w : ¬l.workspace.Contains a) (s : ¬l.stateRegion.Contains a)
    (update : ¬l.actions.Contains a) (k : ¬l.stack.Contains a) : Outside l a :=
  ⟨w,s,update,fun h => k ((Layout.stack_partition v).2.2.1.2 a h),
    fun h => k ((Layout.stack_partition v).2.1.2 a h)⟩

theorem record (h : Outside l a) (v : l.Valid) : ¬l.record.Contains a :=
  fun x => h.work ((Layout.record_inside v).2 a x)

theorem scratch (h : Outside l a) (v : l.Valid) : ¬l.decoder.Contains a :=
  fun x => h.work ((Layout.decoder_inside v).2 a x)

theorem output (h : Outside l a) (v : l.Valid) : ¬l.output.Contains a :=
  fun x => h.work ((Layout.output_inside v).2 a x)

theorem node (h : Outside l a) (v : l.Valid) : ¬(OnAddNode.belowSP l.childSP l.target.nodeBytes).Contains a :=
  fun x => h.decoder ((Layout.stack_partition v).2.2.2.1.2 a x)

end Outside
end Discv5.NodesRecord
