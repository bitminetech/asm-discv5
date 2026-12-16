import Proofs.Discv5NodesRecordFindLoan
import Proofs.Discv5NodesRecordOutcome

namespace Discv5.NodesRecord.Layout

open Discv5.Baseline
open Discv5.OnAddNode (Inside window_inside window_base)

variable {l : Layout} (v : l.Valid) {idx : Nat} (slot : l.lookupIndex = some idx)
include v

def stateField (l : Layout) : Region := ⟨l.workspace.base+8#64,8⟩

theorem field_inside : Inside l.stateField l.workspace :=
  window_inside v.workspaceValid (by have := v.workspaceRoom; omega) (by have := v.workspaceRoom; omega)

theorem field_aligned : l.stateField.base.toNat % 8 = 0 := by
  have base := window_base v.workspaceValid (off := 8) (by have := v.workspaceRoom; omega)
  change l.stateField.base.toNat = _ at base
  rw [base]
  have := v.workspaceAligned
  omega

theorem insert_room : l.workspace.base.toNat + 16 ≤ 2^64 ∧ l.state.toNat + 104 ≤ 2^64 := by
  have work := v.workspaceValid
  have room := v.workspaceRoom
  have state : l.state.toNat + 245392 ≤ 2^64 := v.stateValid
  unfold Region.Valid at work
  omega

include slot

theorem array_inside : Inside l.candidates l.stateRegion :=
  (lookup_writes v slot).2.1.trans (lookup_bounds v slot).1

theorem stable_insert {a : Address} (write : l.childStack.Contains a ∨ l.candidates.Contains a) :
    ¬l.stateField.Contains a ∧ ¬l.selfId.Contains a ∧ ¬l.view.Contains a := by
  rcases write with k|c
  · have stk := (stack_partition v).2.2.1.2 a k
    exact ⟨fun h => v.workspaceStack a ((field_inside v).2 a h) stk,
      fun h => v.stateStack a ((self_inside v).2 a h) stk,
      fun h => v.workspaceStack a ((view_inside v).2 a h) stk⟩
  · have st := (array_inside v slot).2 a c
    have head : Inside l.selfId l.header := by
      have ok : l.header.Valid := by
        change l.state.toNat + 2096 ≤ 2^64
        have : l.state.toNat + 245392 ≤ 2^64 := v.stateValid
        omega
      exact window_inside ok (by change 72 < 2096; decide) (by change 72+32 ≤ 2096; decide)
    exact ⟨fun h => v.stateWorkspace a st ((field_inside v).2 a h),
      fun h => (lookup_separate v slot).2.2 a (head.2 a h) ((lookup_writes v slot).2.1.2 a c),
      fun h => v.stateWorkspace a st ((view_inside v).2 a h)⟩

theorem insert_disjoint {r k : Region} (stack : Inside k l.childStack)
    (stable : r = l.stateField ∨ r = l.selfId ∨ r = l.view ∨ r = l.link) :
    r.Disjoint k ∧ r.Disjoint l.candidates := by
  have disjoint (a : Address) (hit : r.Contains a)
      (write : l.childStack.Contains a ∨ l.candidates.Contains a) : False := by
    obtain ⟨ctx,id,node⟩ := stable_insert v slot write
    rcases stable with rfl|rfl|rfl|rfl
    · exact ctx hit
    · exact id hit
    · exact node hit
    · rcases write with stk|cand
      · exact (stack_partition v).2.2.2.2.1 a stk hit
      · exact v.stateStack a ((array_inside v slot).2 a cand) ((stack_partition v).2.1.2 a hit)
  exact ⟨fun a h b => disjoint a h (.inl (stack.2 a b)),fun a h b => disjoint a h (.inr b)⟩

end Discv5.NodesRecord.Layout
