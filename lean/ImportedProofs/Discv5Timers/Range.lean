import ImportedProofs.Discv5Timers.Fields

namespace Discv5.Timers

def InBounds : Op → Prop
  | .check j => j < 32
  | .scan j | .pending j => j < NodeFind.slotCount
  | _ => True

theorem peer_range {i : Input} {a : Bool} {op : Op}
    (hit : op ∈ checkPeer i a) : InBounds op := by
  unfold checkPeer at hit
  cases win : oldest i NodeFind.slotCount with
  | none =>
    rw [win] at hit
    simp only [List.mem_singleton] at hit
    subst op
    trivial
  | some j =>
    rw [win] at hit
    have lt := (selected_first win).1
    cases a <;> simp at hit
    · rcases hit with rfl|rfl|rfl <;> trivial
    · rcases hit with rfl|rfl|rfl|rfl <;> first | exact lt | trivial

theorem in_bounds {i : Input} {a : Bool} {op : Op} (hit : op ∈ route i a) : InBounds op := by
  simp only [route,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_range] at hit
  rcases hit with (((((rfl|⟨j,lt,h⟩)|h)|h)|rfl)|⟨j,_,h⟩)|rfl
  · trivial
  · unfold inspect at h
    split at h <;> simp at h
    · rcases h with rfl|rfl|rfl <;> first | exact lt | trivial
    · rcases h with rfl|rfl <;> first | exact lt | trivial
  · unfold peers at h
    split at h
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at h
      rcases h with ((rfl|rfl)|⟨j,lt,rfl⟩)|h
      · trivial
      · trivial
      · exact lt
      · exact peer_range h
    · simp only [List.mem_singleton] at h
      subst op
      trivial
  · unfold replenish at h
    split at h
    · simp at h
      rcases h with rfl|rfl|rfl <;> trivial
    · simp at h
      subst op
      trivial
  · trivial
  · simp [progress] at h
    rcases h with rfl|rfl <;> trivial
  · trivial

end Discv5.Timers
