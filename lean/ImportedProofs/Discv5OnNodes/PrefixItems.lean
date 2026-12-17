import ImportedProofs.Discv5OnNodes.Spans

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


/-- Items consumed before a preorder index. A record may occupy many
    descriptors but is processed only at its root. -/
def consumed (p j : Nat) : List Item → List Item
  | [] => []
  | x :: xs => if p < j then x :: consumed (p+subtreeRecords x) j xs else []

def prefixItems (a : Query) (j : Nat) :=
  consumed (start a) j ((entries a).getD [])

theorem consumed_begin (p : Nat) (xs : List Item) : consumed p p xs = [] := by
  cases xs <;> simp [consumed]

theorem consumed_split (p : Nat) (xs ys : List Item) :
    consumed p (p+childrenRecords xs) (xs++ys) = xs := by
  induction xs generalizing p with
  | nil => exact consumed_begin _ _
  | cons x xs ih =>
    have pos := subtree_pos x
    rw [List.cons_append,childrenRecords,consumed,if_pos (by omega),← Nat.add_assoc,ih]

theorem prefix_begin (a : Query) : prefixItems a (start a) = [] :=
  consumed_begin _ _

theorem prefix_all (a : Query) : prefixItems a (stop a) = (entries a).getD [] := by
  simpa only [List.append_nil] using consumed_split (start a) ((entries a).getD []) []

theorem Child.prefix {a : Query} {j : Nat} {x : Item} (h : Child a j x) :
    prefixItems a (j+subtreeRecords x) = prefixItems a j ++ [x] := by
  obtain ⟨xs,ys,hit,rfl⟩ := h
  have size : childrenRecords (xs++[x]) = childrenRecords xs + subtreeRecords x := by
    simp [children_sum]
  simp only [prefixItems,hit,Option.getD_some]
  rw [consumed_split (start a) xs (x::ys)]
  have eq := consumed_split (start a) (xs++[x]) ys
  rw [size,← Nat.add_assoc,List.append_assoc,List.singleton_append] at eq
  exact eq

end Discv5.OnNodes
