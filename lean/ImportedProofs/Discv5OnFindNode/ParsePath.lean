import ImportedProofs.Discv5OnFindNode.Subtrees
import ImportedProofs.Discv5OnFindNode.Dedup

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def readOps (j : Nat) (ds : List Nat) : List Item → List Op
  | [] => [.body .inspect]
  | x :: xs => .body .inspect :: .item j x :: .body .decode ::
    match scalar x with
    | none => []
    | some v => checkValue ds v ++ readOps (j+subtreeRecords x) (insert ds v.toNat) xs

def afterRead : Option (List Nat) → Phase
  | none => .leave
  | some ds => .beginSelect ds

theorem read_bound (j : Nat) {ds : List Nat} (valid : Valid ds) (xs : List Item) :
    (readOps j ds xs).length ≤ 55 * xs.length + 1 := by
  induction xs generalizing j ds with
  | nil => simp [readOps]
  | cons x xs ih =>
    rw [readOps]
    cases scalar x with
    | none =>
      simp
      omega
    | some v =>
      have cost := check_bound valid v
      have tail := ih (j+subtreeRecords x) (insert_valid valid v.toNat)
      simp only [List.length_cons,List.length_append]
      omega

variable {i : Input} {l : Layout}

theorem read_path (ok : WellFormed l i) (left right : List Item)
    (all : operands i.query = some (left ++ right))
    (ds : List Nat) (valid : Valid ds)
    (acc : accepted i.query = collect ds (right.map describe)) :
    Path (Edge i) (.inspect (first i.query+1+childrenRecords left) ds)
      (readOps (first i.query+1+childrenRecords left) ds right) (afterRead (accepted i.query)) := by
  induction right generalizing left ds with
  | nil =>
    rw [List.append_nil] at all
    change accepted i.query = some ds at acc
    rw [← limit_eq all,acc]
    exact .single (.collected ds acc)
  | cons x xs ih =>
    let j := first i.query + 1 + childrenRecords left
    have child : Child i.query j x := ⟨left,xs,all,rfl⟩
    have size := ok.bounded _ all x (by simp)
    rw [readOps]
    apply Path.cons (.more j ds x child (child_bounds child).1)
    apply Path.cons (.item j ds x child)
    rw [List.map_cons,collect,← scalar_eq size] at acc
    cases value : scalar x with
    | none =>
      rw [value] at acc
      change accepted i.query = none at acc
      rw [acc]
      exact .single (.invalid _ ds x value (by rw [selected_eq,acc]; rfl))
    | some v =>
      rw [value] at acc
      apply Path.cons (.valid _ ds x v value)
      have tail := ih (left ++ [x]) (by simpa using all) _ (insert_valid valid v.toNat) acc
      have pos : first i.query + 1 + childrenRecords (left ++ [x]) = j + subtreeRecords x := by
        simp only [j,children_append,childrenRecords,Nat.add_zero,Nat.add_assoc]
      rw [pos] at tail
      exact (check_path _ valid v).append tail

def fieldOps (q : Query) : List Op :=
  .body .present ::
    match (q.children[1]? : Option Item) with
    | none => []
    | some (.bytes _) => [.body .kind]
    | some (.list xs) => .body .kind :: .body .parse :: readOps (first q+1) [] xs

theorem empty_valid : Valid [] := ⟨by decide,by simp,by simp⟩

theorem field_path (ok : WellFormed l i) :
    Path (Edge i) .present (fieldOps i.query) (afterRead (accepted i.query)) := by
  unfold fieldOps
  cases hit : i.query.children[1]? with
  | none =>
    have miss : accepted i.query = none := by simp [accepted,descriptors,operands,hit]
    rw [miss]
    exact .single (.absent hit)
  | some x =>
    apply Path.cons (.present x hit)
    cases x with
    | bytes b =>
      have miss : accepted i.query = none := by simp [accepted,descriptors,operands,hit]
      rw [miss]
      exact .single (.wrong b hit)
    | list xs =>
      have found := operands_iff.mpr hit
      apply Path.cons (.list xs hit)
      apply Path.cons (.parse xs found)
      exact read_path ok [] xs found [] empty_valid (by rw [accepted,descriptors,found]; rfl)

theorem field_bound (q : Query) (valid : (shape q).Valid) : (fieldOps q).length ≤ 70404 := by
  unfold fieldOps
  cases hit : q.children[1]? with
  | none => simp
  | some x =>
    cases x with
    | bytes b => simp
    | list xs =>
      have len := child_length (operands_iff.mpr hit) valid
      have bound := read_bound (first q+1) empty_valid xs
      simp only [List.length_cons]
      omega

end Discv5.OnFindNode
