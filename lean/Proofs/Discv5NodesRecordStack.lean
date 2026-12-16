import Models.Discv5NodesRecordLayout
import Proofs.Discv5OnAddNodeLayout

namespace Discv5.NodesRecord.Layout

open Discv5.Baseline
open Discv5.OnAddNode (Inside Target belowSP below_base ends_before)

variable {l : Layout} (v : l.Valid)
include v

theorem child_sp : l.childSP.toNat =
    l.sp.toNat - (frameBytes l.target + l.target.linkBytes) := by
  have room := v.stackRoom
  unfold depth at room
  exact below_base (by omega)

theorem child_alignment : l.childSP.toNat % 16 = l.target.linkBytes := by
  have align := v.stackAligned
  have room := v.stackRoom
  rw [child_sp v]
  cases e : l.target <;> rw [e] at room align <;>
    simp only [depth, frameBytes, Target.localBytes, Target.linkBytes, Target.decoderBytes] at * <;> omega

theorem stack_partition :
    Inside l.saved l.stack ∧ Inside l.link l.stack ∧ Inside l.childStack l.stack ∧
    Inside (belowSP l.childSP l.target.nodeBytes) l.childStack ∧ l.childStack.Disjoint l.link ∧
    l.childStack.Disjoint l.saved ∧ l.link.Disjoint l.saved := by
  have room := v.stackRoom
  have child := child_sp v
  have sub : l.target.nodeBytes ≤ l.target.decoderBytes := by cases l.target <;> decide
  have fit := l.sp.isLt
  unfold depth at room
  have save := below_base (sp := l.sp) (n := frameBytes l.target) (by omega)
  have low := below_base v.stackRoom
  unfold depth at low
  have dec := below_base (sp := l.childSP) (n := l.target.decoderBytes) (by omega)
  have node := below_base (sp := l.childSP) (n := l.target.nodeBytes) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ends_before ?_, ends_before ?_, ends_before ?_⟩
  all_goals
    simp only [saved, stack, belowSP, link, childStack, Inside, Region.Valid,
      Region.Contains, dec, node, save, low, child, depth]
    first | omega | exact ⟨by omega, fun a h => by omega⟩

theorem child_loan {n : Nat} (size : n ≤ l.target.decoderBytes) :
    Inside (belowSP l.childSP n) l.childStack := by
  have room := v.stackRoom
  unfold depth at room
  have child := child_sp v
  have dec := below_base (sp := l.childSP) (n := l.target.decoderBytes) (by omega)
  have localBase := below_base (sp := l.childSP) (n := n) (by omega)
  have fit := l.childSP.isLt
  simp only [childStack, belowSP, Inside, Region.Valid, Region.Contains, dec, localBase]
  exact ⟨by omega, fun _ h => by omega⟩

end Discv5.NodesRecord.Layout
