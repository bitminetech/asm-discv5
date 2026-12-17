import ImportedProofs.Discv5OnFindNode.SlotPath

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def searchOps (i : Input) (d : Nat) (ys : List Selector) : List Op :=
  if d = 0 then [.body (.self ys.length)]
  else .body .remote :: scanOps i d 0 ys NodeFind.slotCount

theorem search_bound (i : Input) (d : Nat) (ys : List Selector) :
    (searchOps i d ys).length ≤ 3096 := by
  unfold searchOps
  split
  · simp
  · rw [List.length_cons]
    exact Nat.succ_le_succ (scan_bound i d 0 ys NodeFind.slotCount)

def processOps (i : Input) (n : Nat) (ys : List Selector) : List Nat → List Op
  | [] => [.body .results]
  | d :: ds => .body .results :: .body .room ::
    if ys.length = 16 then [] else .body (.next n) ::
      (searchOps i d ys ++ processOps i (n+1) ((ys ++ results i.table d).take 16) ds)

theorem process_bound (i : Input) (n : Nat) (ys : List Selector) (ds : List Nat) :
    (processOps i n ys ds).length ≤ 3099 * ds.length + 1 := by
  induction ds generalizing n ys with
  | nil => simp [processOps]
  | cons d ds ih =>
    have one := search_bound i d ys
    have tail := ih (n+1) ((ys ++ results i.table d).take 16)
    rw [processOps]
    split <;> simp only [List.length_cons,List.length_nil,List.length_append] <;> omega

theorem search_path (i : Input) (ds : List Nat) (n : Nat) (ys : List Selector) (d : Nat)
    (room : ys.length < 16) (hit : ds[n]? = some d) :
    Path (Edge i) (.next ds n ys) (.body (.next n) :: searchOps i d ys)
      (.results ds (n+1) ((ys ++ results i.table d).take 16)) := by
  unfold searchOps results
  split
  · rename_i zero
    subst d
    rw [List.take_of_length_le (by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega)]
    exact .cons (.zero ds n ys hit) (.single (.self ds (n+1) ys))
  · rename_i pos
    apply Path.cons (.positive ds n ys d hit pos)
    apply Path.cons (.remote ds (n+1) ys d)
    rw [List.range_eq_range']
    exact scan_path i ds (n+1) ys d 0 NodeFind.slotCount (Nat.le_of_lt room) rfl

theorem take_early {α : Type} (xs ys : List α) :
    (xs.take 16 ++ ys).take 16 = (xs ++ ys).take 16 := by
  by_cases small : xs.length ≤ 16
  · rw [List.take_of_length_le small]
  have len : (xs.take 16).length = 16 := by rw [List.length_take]; omega
  rw [List.take_append_of_le_length (by omega : 16 ≤ (xs.take 16).length),
    List.take_of_length_le (by omega : (xs.take 16).length ≤ 16),
    List.take_append_of_le_length (by omega : 16 ≤ xs.length)]

theorem process_path (i : Input) (ds left right : List Nat) (ys : List Selector)
    (pieces : ds = left ++ right) (size : ys.length ≤ 16)
    (want : selected i = some ((ys ++ right.flatMap (results i.table)).take 16)) :
    Path (Edge i) (.results ds left.length ys) (processOps i left.length ys right) .measure := by
  induction right generalizing left ys with
  | nil =>
    rw [List.append_nil] at pieces
    subst left
    simp only [List.flatMap_nil,List.append_nil,List.take_of_length_le size] at want
    exact .single (.exhausted ds ys want)
  | cons d xs ih =>
    have len : left.length < ds.length := by simp [pieces]
    have hit : ds[left.length]? = some d := by simp [pieces]
    rw [processOps]
    apply Path.cons (.results ds left.length ys len)
    split
    · rename_i full
      rw [List.take_append_of_le_length (Nat.le_of_eq full.symm),List.take_of_length_le size] at want
      exact .single (.filled ds left.length ys full want)
    · rename_i free
      have room := Nat.lt_of_le_of_ne size free
      apply Path.cons (.room ds left.length ys room)
      have tail := ih (left ++ [d]) ((ys ++ results i.table d).take 16)
        (by simp [pieces]) (by rw [List.length_take]; omega) (by
          rw [take_early,List.append_assoc]
          rw [List.flatMap_cons] at want
          exact want)
      rw [List.length_append,List.length_cons,List.length_nil] at tail
      exact (search_path i ds left.length ys d room hit).append tail

end Discv5.OnFindNode
