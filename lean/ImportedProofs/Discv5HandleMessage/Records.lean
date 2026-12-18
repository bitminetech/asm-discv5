import ImportedProofs.Discv5RLPDecode.Expected
import Reference.Discv5MsgField
import Proofs.Discv5HandleMessage

namespace Discv5.HandleMessage
open Rlp.Reference
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail)
set_option maxHeartbeats 1200000

variable {rs : Array Record} {body : ByteArray} {first stop j : Nat}

theorem partition_size (part : Partition rs first stop) :
    first + ((childIndices rs first stop).map fun j => (recordAt rs j).items).sum = stop := by
  induction part with
  | done => rw [childIndices,if_neg (Nat.lt_irrefl _)]; simp
  | @next i stop inside positive rest ih =>
    have bound := rest.ordered
    rw [childIndices,if_pos (by omega),Nat.max_eq_right positive,List.map_cons,List.sum_cons]
    omega

theorem children_sum (xs : List Item) : childrenRecords xs = (xs.map subtreeRecords).sum := by
  induction xs with
  | nil => rw [childrenRecords]; rfl
  | cons x xs ih => rw [childrenRecords,ih,List.map_cons,List.sum_cons]

def children (rs : Array Record) (body : ByteArray) (i : Nat) :=
  (childrenOf rs i).map (itemAt rs body)

theorem fields (hi : j < rs.size) (kind : (recordAt rs j).kind = .list) :
    itemAt rs body j = .list (children rs body j) := by
  rw [itemAt.eq_def,dif_pos hi]
  simp [kind,children]

theorem span (wf : WellFormed rs body) (j : Nat) (hi : j < rs.size) :
    subtreeRecords (itemAt rs body j) = (recordAt rs j).items := by
  obtain ⟨_,bound,shape⟩ := wf.record j hi
  cases kind : (recordAt rs j).kind with
  | bytes =>
    rw [itemAt.eq_def,dif_pos hi]
    simp only [kind,subtreeRecords]
    simp only [kind] at shape
    exact shape.1.symm
  | list =>
    simp only [kind] at shape
    have widths : (children rs body j).map subtreeRecords =
        (childrenOf rs j).map fun k => (recordAt rs k).items := by
      rw [children,List.map_map]
      apply List.map_congr_left
      intro k mem
      have bounds := childIndices_bounds rs _ _ k mem
      exact span wf k (by omega)
    rw [fields hi kind,subtreeRecords,children_sum,widths,childrenOf]
    have := partition_size shape
    omega
termination_by rs.size - j
decreasing_by omega

theorem widths (wf : WellFormed rs body) (part : Partition rs first stop)
    (read : Nat → BitVec 64)
    (counts : ∀ k < rs.size, read k = BitVec.ofNat 64 (recordAt rs k).items) :
    EncodedTail read first
      (((childIndices rs first stop).map (itemAt rs body)).map subtreeRecords) := by
  induction part with
  | done => rw [childIndices,if_neg (Nat.lt_irrefl _)]; exact True.intro
  | @next i stop inside positive rest ih =>
    have bound := rest.ordered
    rw [childIndices,if_pos (by omega),Nat.max_eq_right positive,List.map_cons,List.map_cons,
      span wf i inside,EncodedTail]
    exact ⟨counts i inside,ih⟩

theorem child_at (wf : WellFormed rs body) (part : Partition rs first stop)
    {x : Item} {k : Nat}
    (hit : ((childIndices rs first stop).map (itemAt rs body))[k]? = some x) :
    let index := first +
      ((((childIndices rs first stop).map (itemAt rs body)).take k).map subtreeRecords).sum
    index < rs.size ∧ itemAt rs body index = x := by
  induction part generalizing k with
  | done => rw [childIndices,if_neg (Nat.lt_irrefl _)] at hit; simp at hit
  | @next i stop inside positive rest ih =>
    have bound := rest.ordered
    rw [childIndices,if_pos (by omega),Nat.max_eq_right positive,List.map_cons] at hit ⊢
    cases k with
    | zero => simp at hit; simpa using And.intro inside hit
    | succ k =>
      rw [List.getElem?_cons_succ] at hit
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,span wf i inside,← Nat.add_assoc]
      exact ih hit

end Discv5.HandleMessage
