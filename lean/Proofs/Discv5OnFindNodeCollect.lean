import Reference.Discv5OnFindNode

namespace Discv5.OnFindNode

structure Valid (ds : List Nat) : Prop where
  size : ds.length ≤ 16
  unique : ds.Nodup
  range : ∀ d ∈ ds, d ≤ 256

theorem insert_valid {ds : List Nat} (h : Valid ds) (d : Nat) : Valid (insert ds d) := by
  unfold insert
  split
  · rename_i accept
    refine ⟨?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · refine List.nodup_append.mpr ⟨h.unique,by simp,?_⟩
      intro a inside b last eq
      have same : b = d := by simpa using last
      exact accept.2.2 ((eq.trans same) ▸ inside)
    · intro n hmem
      rcases List.mem_append.mp hmem with old | last
      · exact h.range n old
      · have : n = d := by simpa using last
        exact this ▸ accept.1
  · exact h

theorem collect_valid {ds out : List Nat} {xs : List ItemUInt.Item} (h : Valid ds)
    (result : collect ds xs = some out) : Valid out := by
  induction xs generalizing ds with
  | nil =>
    have : ds = out := Option.some.inj result
    exact this ▸ h
  | cons x xs ih =>
    rw [collect] at result
    split at result
    · contradiction
    · exact ih (insert_valid h _) result

theorem collect_success (ds : List Nat) (xs : List ItemUInt.Item) :
    (collect ds xs).isSome = true ↔ ∀ x ∈ xs, (ItemUInt.reference (some x)).isSome = true := by
  induction xs generalizing ds with
  | nil => simp [collect]
  | cons x xs ih =>
    cases h : ItemUInt.reference (some x) <;> simp [collect,h,ih]

theorem select_size (t : Table) (ds : List Nat) : (select t ds).length ≤ 16 := by
  rw [select,List.length_take]
  exact Nat.min_le_left _ _

theorem member_valid (t : Table) {ds : List Nat} {j : Nat}
    (h : Selector.member j ∈ select t ds) :
    j < 442 ∧ (t.slots j).marker = 1 ∧ (t.slots j).live ≠ 0 ∧
      LogDistance.reference t.localId (t.slots j).id ∈ ds := by
  obtain ⟨d,mem,hit⟩ := List.mem_flatMap.mp (List.mem_of_mem_take h)
  by_cases zero : d = 0
  · simp [results,zero] at hit
  simp only [results,if_neg zero,List.mem_map] at hit
  obtain ⟨k,ok,eq⟩ := hit
  cases eq
  obtain ⟨bound,good⟩ := List.mem_filter.mp ok
  simp [matchesDistance] at good
  exact ⟨List.mem_range.mp bound,good.1.1,good.1.2,good.2.symm ▸ mem⟩

theorem empty_response (t : Table) : reference t (some []) = some [] := rfl

end Discv5.OnFindNode
