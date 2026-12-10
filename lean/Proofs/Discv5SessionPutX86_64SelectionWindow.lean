import Proofs.Discv5SessionPutX86_64FindParentStack
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem selection_marker_apart {a : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : StagePolicy a g1 g2 stop s) {i : Nat} (bound : i < 256) :
    slotAddress (Discv5.SessionFind.X86_64.table s) i + 64#64 ≠ spillAddress s 7 := by
  have h := (p.slots i bound 64 (by decide)).1 6 (by decide) 0 (by decide)
  simpa using h

theorem selection_trace_window {a : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : StagePolicy a g1 g2 stop s) (count index oldest : Nat)
    (bound : index + count ≤ 256) (oldBound : oldest < 256) :
    ∀ e ∈ selectionTrace s.rip (Discv5.SessionFind.X86_64.table s)
      (Discv5.SessionFind.X86_64.slotData s) count index oldest,
      StackWindowEvent (spillAddress s 7) (spillAddress s 8) e := by
  induction count generalizing index oldest with
  | zero => simp [selectionTrace]
  | succ n ih =>
    intro e member
    simp only [selectionTrace, List.mem_append] at member
    rcases member with probe | later
    · simp only [publicProbeTrace, List.mem_cons, List.not_mem_nil, or_false] at probe
      rcases probe with rfl | rfl | rfl
      · have h := selection_marker_apart p (i := index) (by omega)
        simpa [StackWindowEvent] using h
      all_goals simp [StackWindowEvent]
    · split at later
      · simp at later
      · simp only [List.mem_append] at later
        rcases later with earlier | rest
        · rcases earlier with cmp | advance
          · simp only [publicCompareTrace, List.mem_cons, List.not_mem_nil, or_false] at cmp
            rcases cmp with rfl | rfl
            · have h := selection_marker_apart p (i := oldest) oldBound
              simpa [StackWindowEvent] using h
            · simp [StackWindowEvent]
          · simp only [publicAdvanceTrace, List.mem_cons, List.not_mem_nil, or_false] at advance
            rcases advance with rfl | rfl | rfl <;> simp [StackWindowEvent]
        · split at rest
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
            subst e; simp [StackWindowEvent]
          · exact ih (index + 1) _ (by omega) (by split <;> omega) e rest

theorem selection_parent_window {a : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : StagePolicy a g1 g2 stop s) :
    ∀ e ∈ selectionParentTail s, StackWindowEvent (spillAddress s 7) (spillAddress s 8) e := by
  intro e member
  unfold selectionParentTail at member
  split at member
  · simp only [List.mem_append] at member
    rcases member with earlier | scan
    · rcases earlier with lookup | setup
      · simp only [lookupPublicTrace, List.mem_cons, List.not_mem_nil, or_false] at lookup
        rcases lookup with rfl | rfl | rfl <;> simp [StackWindowEvent]
      · have h := (p.ctx 0 (by decide)).1 6 (by decide) 0 (by decide)
        simp only [scanSetupPublicTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
        rcases setup with rfl | rfl | rfl | rfl
        · simpa [StackWindowEvent, Discv5.SessionFind.X86_64.context] using h
        all_goals simp [StackWindowEvent]
    · exact selection_trace_window p 256 0 0 (by omega) (by omega) e scan
  · simp only [lookupPublicTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp [StackWindowEvent]
end Discv5.SessionPut.X86_64
