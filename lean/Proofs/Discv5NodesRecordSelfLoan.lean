import Proofs.Discv5NodesRecordDistanceLoan
import Reference.Discv5ByteEqual

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Inside window window_inside)
open Discv5.NodeAdd (NodeId idBytes)

def Layout.selfId (l : Layout) := window l.state 72 32

theorem Layout.self_inside {l : Layout} (v : l.Valid) : Inside l.selfId l.stateRegion :=
  window_inside v.stateValid (by change 72 < 245392; decide) (by change 72+32 ≤ 245392; decide)

theorem id_ext {a b : NodeId} (same : ∀ i < 32, idBytes a i = idBytes b i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  let i := 31 - bit / 8
  let k := bit % 8
  have range : i < 32 := by dsimp [i]; omega
  have narrow : k < 8 := Nat.mod_lt _ (by decide)
  have index : 8 * (31 - i) + k = bit := by dsimp [i, k]; omega
  have observe := congrArg (fun byte : BitVec 8 => byte.getLsbD k) (same i range)
  simp only [idBytes, BitVec.getLsbD_extractLsb', narrow, decide_true, Bool.true_and, index] at observe
  exact observe


theorem identifier_check {a b : NodeId} {left right : Nat → BitVec 8}
    (lhs : ∀ i < 32, idBytes a i = left i) (rhs : ∀ i < 32, idBytes b i = right i) :
    Reference.byteEqual left right 32 = (if b = a then 1 else 0) := by
  have eq : Reference.byteEqual left right 32 = 1 ↔ b = a := by
    rw [Reference.byteEqual_eq_one_iff]
    constructor
    · intro same
      exact id_ext (fun i hi => (rhs i hi).trans ((same i hi).symm.trans (lhs i hi).symm))
    · rintro rfl i hi
      exact (lhs i hi).symm.trans (rhs i hi)
  by_cases same : b = a
  · rw [if_pos same]; exact eq.mpr same
  · rw [if_neg same]
    have ne : Reference.byteEqual left right 32 ≠ 1 := fun h => same (eq.mp h)
    unfold Reference.byteEqual at ne ⊢
    split
    · rename_i yes
      rw [if_pos yes] at ne
      exact (ne rfl).elim
    · rfl

end Discv5.NodesRecord
