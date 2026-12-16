import Proofs.Discv5NodesRecordInitial

namespace Discv5.NodesRecord.Layout
open Discv5.Baseline
open Discv5.OnAddNode (Inside window_inside window_base)
open Discv5.Reference.CandidateFind (slotAddress)

variable {l : Layout} (v : l.Valid) {idx : Nat} (slot : l.lookupIndex = some idx)
include v

theorem child_room : l.target.decoderBytes ≤ l.childSP.toNat := by
  have room := v.stackRoom
  unfold depth at room
  rw [child_sp v]
  omega

theorem query_inside : Inside ⟨l.view.base,32⟩ l.workspace := by
  have h := Field.dest_workspace .identifier v
  simpa [Field.dest,Field.offset,Field.width,OnAddNode.window] using h

theorem stack_separation {r k : Region} (data : Inside r l.workspace ∨ Inside r l.stateRegion ∨
    Inside r l.actions) (loan : Inside k l.childStack) : r.Disjoint k := by
  intro a x y
  apply DataByte.child _ v (loan.2 a y)
  exact data.elim (fun w => .inl (w.2 a x))
    (fun h => .inr (h.elim (fun st => .inl (st.2 a x)) (fun act => .inr (act.2 a x))))

include slot

theorem lookup_region : Inside ⟨l.lookup,1848⟩ l.stateRegion := by
  obtain ⟨h,base,_⟩ := lookup_bounds v slot
  rw [← base]
  exact h

theorem count_alignment : (l.lookup+48#64).toNat % 8 = 0 := by
  have addr := window_base (lookup_region v slot).1 (off := 48) (by change 48 < 1848; decide)
  change (l.lookup + 48#64).toNat = l.lookup.toNat + 48 at addr
  have := (lookup_bounds v slot).2.2.2.2
  omega

theorem candidate_id {i : Nat} (hi : i < 16) :
    Inside ⟨slotAddress l.lookup i,32⟩ l.stateRegion := by
  have row := lookup_region v slot
  exact (window_inside row.1 (off := 56 + i*112) (n := 32)
    (by change _ < 1848; omega) (by change _ ≤ 1848; omega)).trans row

theorem candidate_count : Inside ⟨l.lookup+48#64,8⟩ l.stateRegion := by
  have row := lookup_region v slot
  exact (window_inside row.1 (off := 48) (n := 8) (by change 48 < 1848; decide) (by change 48+8 ≤ 1848; decide)).trans row

end Discv5.NodesRecord.Layout
