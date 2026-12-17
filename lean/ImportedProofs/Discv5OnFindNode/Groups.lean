import ImportedProofs.Discv5OnFindNode.Query

namespace Discv5.OnFindNode
open NodesSend (Request Record)
open NodesPack (Ready groups packet rest)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem same_count (k : Nat) (r : Request) (n : Word) :
    (groups k {r with total := n}).length = (groups k r).length := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [groups,groups,List.length_cons,List.length_cons]
    have eq : rest {r with total := n} = {rest r with total := n} := rfl
    rw [eq]
    simp only
    split
    · rfl
    · rw [ih]

theorem size_bound {xs : List Record} (valid : ∀ rec ∈ xs, rec.Canonical) :
    NodesPack.size xs ≤ 300 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one := (valid x (by simp)).2
    have many := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    rw [NodesPack.size_cons,List.length_cons]
    omega

/-- A non-final packet must have consumed at least three records. A
    fourth record that does not fit can occupy at most 300 bytes. -/
theorem packet_prefix {r : Request} (h : Ready r) (more : (rest r).records ≠ []) :
    (rest r).records.length + 3 ≤ r.records.length := by
  have eq := NodesPack.split_packet r
  have canonical : ∀ x ∈ (packet r).records, x.Canonical := by
    intro x hx
    apply h.canonical
    rw [← eq]
    exact List.mem_append_left _ hx
  have fits := size_bound canonical
  have len := congrArg List.length eq
  rw [List.length_append] at len
  cases e : (rest r).records with
  | nil => contradiction
  | cons x xs =>
    have large := NodesPack.maximal r x xs e
    have last := (h.canonical x (by rw [← eq]; exact List.mem_append_right _ (by rw [e]; simp))).2
    change 1000 < NodesPack.size (packet r).records + x.bytes.length at large
    rw [e] at len
    omega

theorem packet_budget (k : Nat) (r : Request) (h : Ready r) :
    3 * ((groups k r).length - 1) ≤ r.records.length := by
  induction k generalizing r with
  | zero => simp [groups]
  | succ k ih =>
    rw [groups]
    split
    · simp
    · rename_i more
      have left := packet_prefix h (fun e => more (by simp [e]))
      have right := ih _ (NodesPack.rest_ready h)
      rw [List.length_cons]
      omega

variable {l : Layout} {i : Input}

theorem packet_count (ok : WellFormed l i) :
    1 ≤ packets l i ∧ packets l i ≤ 6 := by
  have h : Ready (measure l i) := ready ok 0
  have lim := packet_budget (measure l i).records.length (measure l i) h
  have size : (measure l i).records.length ≤ 16 := by
    simpa [measure,request] using selected_size i
  change 3 * (packets l i - 1) ≤ _ at lim
  exact ⟨(NodesPack.plan h).positive,by omega⟩

theorem response_count (l : Layout) (i : Input) :
    (NodesPack.reference (response l i)).length = packets l i :=
  same_count (measure l i).records.length (measure l i) (BitVec.ofNat 64 (packets l i))

theorem announced (ok : WellFormed l i) (g : Request)
    (hit : g ∈ NodesPack.reference (response l i)) :
    g.total.toNat = (NodesPack.reference (response l i)).length ∧
      g.id = i.id ∧ g.source = i.source := by
  have plan := NodesPack.plan (show Ready (response l i) from ready ok _)
  obtain ⟨_,_,total,src,id⟩ := plan.valid g hit
  refine ⟨?_,id,src⟩
  rw [total,response_count]
  change (BitVec.ofNat 64 (packets l i)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := packet_count ok; omega)]

end Discv5.OnFindNode
