import ImportedProofs.Discv5OnNodes.Query

namespace Discv5.OnNodes
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {a : Query} {xs : List Item} {j : Nat} {x : Item}

theorem subtree_pos (x : Item) : 0 < subtreeRecords x := by
  cases x <;> simp [subtreeRecords]

theorem children_sum (xs : List Item) :
    childrenRecords xs = (xs.map subtreeRecords).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [childrenRecords,ih]

theorem children_size (xs : List Item) : xs.length ≤ childrenRecords xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [childrenRecords,List.length_cons]
    have := subtree_pos x
    omega

theorem entries_iff : entries a = some xs ↔ a.children[2]? = some (.list xs) := by
  unfold entries
  cases a.children[2]? with
  | none => simp
  | some item => cases item <;> simp

def start (a : Query) := first a 2 + 1
def stop (a : Query) := start a + childrenRecords ((entries a).getD [])

theorem stop_eq (ok : entries a = some xs) : stop a = start a + childrenRecords xs := by
  rw [stop,ok,Option.getD_some]

theorem stop_bound (ok : entries a = some xs) : stop a ≤ (shape a).records := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (entries_iff.mp ok)
  have parts := congrArg (fun ys : List Item => (ys.map subtreeRecords).sum)
    (List.take_append_drop 2 a.children)
  rw [List.drop_eq_getElem_cons lt,eq] at parts
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,subtreeRecords] at parts
  rw [stop_eq ok]
  change 1 + ((a.children.take 2).map subtreeRecords).sum + 1 + childrenRecords xs ≤
    1 + (a.children.map subtreeRecords).sum
  omega

theorem visit_items (p : Nat) (xs : List Item) : (visits p xs).map Visit.item = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [visits,ih]

theorem visit_count (p : Nat) (xs : List Item) : (visits p xs).length = xs.length := by
  simpa using congrArg List.length (visit_items p xs)

theorem visit_bound (ok : entries a = some xs) (valid : (shape a).Valid) :
    (visits (start a) xs).length ≤ 1280 := by
  rw [visit_count]
  have room := stop_bound ok
  rw [stop_eq ok] at room
  have span := children_size xs
  have full : (shape a).records ≤ 1280 := valid.1
  omega

def Child (a : Query) (p : Nat) (x : Item) :=
  ∃ before after, entries a = some (before ++ x :: after) ∧ p = start a + childrenRecords before

theorem Child.bounds (h : Child a j x) :
    j < stop a ∧ j + subtreeRecords x ≤ stop a ∧ stop a ≤ (shape a).records := by
  obtain ⟨left,right,hit,rfl⟩ := h
  have lim := stop_bound hit
  have size : childrenRecords (left ++ x :: right) =
      childrenRecords left + (subtreeRecords x + childrenRecords right) := by
    have add (u v : List Item) : childrenRecords (u ++ v) = childrenRecords u + childrenRecords v := by
      simp only [children_sum,List.map_append,List.sum_append]
    rw [add,childrenRecords]
  rw [stop_eq hit,size] at lim ⊢
  have pos := subtree_pos x
  omega

theorem Child.visited (ok : entries a = some xs) {v : Visit}
    (hit : v ∈ visits (start a) xs) : Child a v.index v.item := by
  suffices ∀ p ys, v ∈ visits p ys → ∃ before after,
      ys = before ++ v.item :: after ∧ v.index = p + childrenRecords before by
    obtain ⟨before,after,eq,idx⟩ := this _ _ hit
    exact ⟨before,after,ok.trans (congrArg some eq),idx⟩
  intro p ys
  induction ys generalizing p with
  | nil => simp [visits]
  | cons y ys ih =>
    rw [visits,List.mem_cons]
    rintro (rfl | rest)
    · exact ⟨[],ys,rfl,by simp [childrenRecords]⟩
    · obtain ⟨before,after,rfl,idx⟩ := ih _ rest
      exact ⟨y :: before,after,rfl,by rw [childrenRecords,idx,Nat.add_assoc]⟩

end Discv5.OnNodes
