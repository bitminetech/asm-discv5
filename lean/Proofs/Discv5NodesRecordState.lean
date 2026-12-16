import Models.Discv5NodesRecordLayout
import Proofs.Discv5OnAddNodeLayout

namespace Discv5.NodesRecord.Layout

open Discv5.Baseline
open Discv5.OnAddNode (Inside window window_base window_inside ends_before)
open Discv5.Reference.CandidateFind (lookupSize)

variable {l : Layout} (v : l.Valid)
include v

theorem request_bounds :
    Inside l.request l.stateRegion ∧
    l.request.base.toNat = l.state.toNat + (233136 + 152*l.requestIndex) ∧
    l.request.base.toNat % 8 = 0 := by
  have ri := v.requestBound
  have off : 233136 + 152*l.requestIndex < l.stateRegion.size := by simp [stateRegion]; omega
  have base : l.request.base.toNat = l.state.toNat + (233136 + 152*l.requestIndex) :=
    window_base v.stateValid off
  refine ⟨window_inside v.stateValid off ?_,base,?_⟩
  · change _ ≤ 245392
    omega
  · rw [base]
    have := v.stateAligned
    omega

theorem table_request : l.table.Disjoint l.request := by
  have base : l.table.base.toNat = l.state.toNat + 2096 :=
    window_base v.stateValid (by change 2096 < 245392; decide : 2096 < l.stateRegion.size)
  apply ends_before
  rw [base,(request_bounds v).2.1]
  change _ + 198016 ≤ _
  omega

variable {idx : Nat} (someSlot : l.lookupIndex = some idx)
include someSlot

theorem lookup_bounds :
    Inside (l.lookupSlot idx) l.stateRegion ∧
    (l.lookupSlot idx).base = l.lookup ∧
    l.lookup.toNat = l.state.toNat + (238000 + 1848*idx) ∧
    l.lookup ≠ 0 ∧ l.lookup.toNat % 8 = 0 := by
  have ri := v.lookupBound idx someSlot
  have off : 238000 + 1848*idx < l.stateRegion.size := by change _ < 245392; omega
  have eq : (l.lookupSlot idx).base = l.lookup := by simp [lookup, someSlot]
  have base : l.lookup.toNat = l.state.toNat + (238000 + 1848*idx) := by
    rw [← eq]
    exact window_base v.stateValid off
  refine ⟨window_inside v.stateValid off ?_,eq,base,?_,?_⟩
  · change 238000 + 1848*idx + 1848 ≤ 245392
    omega
  · intro z
    rw [z] at base
    change 0 = _ at base
    omega
  · have := v.stateAligned
    omega

theorem lookup_separate :
    l.request.Disjoint (l.lookupSlot idx) ∧ l.table.Disjoint (l.lookupSlot idx) ∧
    l.header.Disjoint (l.lookupSlot idx) := by
  obtain ⟨_,eq,addr,_⟩ := lookup_bounds v someSlot
  have req := (request_bounds v).2.1
  have ri := v.requestBound
  have tab : l.table.base.toNat = l.state.toNat + 2096 :=
    window_base v.stateValid (by change 2096 < 245392; decide : 2096 < l.stateRegion.size)
  refine ⟨ends_before ?_,ends_before ?_,ends_before ?_⟩ <;> rw [eq,addr]
  · change _ + 152 ≤ _
    omega
  · change _ + 198016 ≤ _
    omega
  · change l.state.toNat + 2096 ≤ _
    omega

theorem lookup_writes :
    Inside l.found (l.lookupSlot idx) ∧ Inside l.candidates (l.lookupSlot idx) ∧
    l.found.Disjoint l.candidates := by
  obtain ⟨⟨valid,_⟩,eq,_⟩ := lookup_bounds v someSlot
  have at40 : 40 < (l.lookupSlot idx).size := by change 40 < 1848; decide
  have at48 : 48 < (l.lookupSlot idx).size := by change 48 < 1848; decide
  unfold found candidates
  rw [← eq]
  refine ⟨window_inside valid at40 ?_,window_inside valid at48 ?_,ends_before ?_⟩
  · change 40 + 8 ≤ 1848
    decide
  · change 48 + (1848-48) ≤ 1848
    decide
  · simp only [window, window_base valid at40, window_base valid at48]
    omega

end Discv5.NodesRecord.Layout
