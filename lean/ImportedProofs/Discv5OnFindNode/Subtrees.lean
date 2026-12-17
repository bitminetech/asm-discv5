import ImportedProofs.Discv5OnFindNode.Flow

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

theorem subtree_pos (x : Item) : 0 < subtreeRecords x := by
  cases x <;> simp [subtreeRecords]

theorem children_sum (xs : List Item) :
    childrenRecords xs = (xs.map subtreeRecords).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [childrenRecords,ih]

theorem children_append (xs ys : List Item) :
    childrenRecords (xs ++ ys) = childrenRecords xs + childrenRecords ys := by
  simp only [children_sum,List.map_append,List.sum_append]

theorem children_size (xs : List Item) : xs.length ≤ childrenRecords xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [childrenRecords,List.length_cons]
    have := subtree_pos x
    omega

theorem operands_iff {q : Query} {xs : List Item} :
    operands q = some xs ↔ q.children[1]? = some (.list xs) := by
  unfold operands
  cases q.children[1]? with
  | none => simp
  | some x => cases x <;> simp

theorem first_bounds {q : Query} {x : Item} (hit : q.children[1]? = some x) :
    first q + subtreeRecords x ≤ (shape q).records := by
  unfold first shape
  change 1 + ((q.children.take 1).map subtreeRecords).sum + _ ≤
    1 + (q.children.map subtreeRecords).sum
  cases e : q.children with
  | nil => simp [e] at hit
  | cons a xs =>
    cases xs with
    | nil => simp [e] at hit
    | cons b bs =>
      have eq : b = x := by simpa [e] using hit
      subst b
      simp only [List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil]
      omega

theorem limit_eq {q : Query} {xs : List Item} (ok : operands q = some xs) :
    limit q = first q + 1 + childrenRecords xs := by
  rw [limit,ok,Option.getD_some]

theorem limit_bound {q : Query} {xs : List Item} (ok : operands q = some xs) :
    limit q ≤ (shape q).records := by
  have size := first_bounds (operands_iff.mp ok)
  rw [subtreeRecords] at size
  rw [limit_eq ok,Nat.add_assoc]
  exact size

theorem child_bounds {q : Query} {j : Nat} {x : Item} (ok : Child q j x) :
    j < limit q ∧ j + subtreeRecords x ≤ limit q ∧ limit q ≤ (shape q).records := by
  obtain ⟨left,right,hit,rfl⟩ := ok
  have h := limit_bound hit
  refine ⟨?_,?_,h⟩
  all_goals
    rw [limit_eq hit,children_append,childrenRecords]
    have := subtree_pos x
    omega

theorem child_length {q : Query} {xs : List Item} (ok : operands q = some xs)
    (valid : (shape q).Valid) : xs.length ≤ 1280 := by
  have bound := limit_bound ok
  rw [limit_eq ok] at bound
  have lim : (shape q).records ≤ 1280 := valid.1
  have := children_size xs
  omega

theorem field_hit (l : Layout) {q : Query} {x : Item} (hit : q.children[1]? = some x) :
    field l q = Reference.MsgField.recordAddress (origin l q) (first q) := by
  unfold field Reference.MsgField.ethlibAddress
  simp only [show (1 : Word).toNat = 1 from rfl,hit,Option.map_some,Option.getD_some]
  rfl

theorem field_missing (l : Layout) {q : Query} (miss : q.children[1]? = none) :
    field l q = 0 := by
  unfold field Reference.MsgField.ethlibAddress
  simp only [show (1 : Word).toNat = 1 from rfl,miss,Option.map_none,Option.getD_none]

end Discv5.OnFindNode
