import Proofs.Discv5SessionPutARM64PrologueTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Every saved-register store in the fixed prologue writes only its
caller-owned frame; no prologue event reads memory. -/
theorem save_events_frame (s : State) (n : Nat) (bound : n ≤ 5) :
    ∀ e ∈ saveEvents s n, e.read = none ∧
      ∀ addr width, e.write = some (addr,width) → ∀ i < width,
        Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (addr+BitVec.ofNat 64 i) := by
  induction n with
  | zero => simp [saveEvents]
  | succ n ih =>
    intro e h
    simp only [saveEvents,List.mem_append,List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih (by omega) e h
    · refine ⟨rfl,?_⟩
      intro addr width eq i hi
      cases eq
      refine ⟨16*(n+1)+i,by omega,?_⟩
      simp [BitVec.ofNat_add,BitVec.add_assoc]

theorem prologue_events_frame (s : State) (base : Address) :
    ∀ e ∈ prologueEvents s base, e.read = none ∧
      ∀ addr width, e.write = some (addr,width) → ∀ i < width,
        Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (addr+BitVec.ofNat 64 i) := by
  intro e h
  simp only [prologueEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl | rfl) | h
  · refine ⟨rfl,?_⟩
    intro addr width eq i hi
    cases eq
    refine ⟨i,by omega,?_⟩
    rfl
  · simp
  · exact save_events_frame s 5 (by decide) e h

theorem save_events_code (s : State) (base : Address) (pc : s.pc = sitePC base (0 : Site))
    (n : Nat) (bound : n ≤ 5) :
    ∀ e ∈ saveEvents s n, ∃ i : Site, e.pc = sitePC base i := by
  induction n with
  | zero => simp [saveEvents]
  | succ n ih =>
    intro e h
    simp only [saveEvents,List.mem_append,List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih (by omega) e h
    · refine ⟨⟨n+2,by omega⟩,?_⟩
      simp [pc,sitePC]

theorem prologue_events_code (s : State) (base : Address) (pc : s.pc = sitePC base (0 : Site)) :
    ∀ e ∈ prologueEvents s base, ∃ i : Site, e.pc = sitePC base i := by
  intro e h
  simp only [prologueEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl | rfl) | h
  · exact ⟨0,pc⟩
  · exact ⟨1,rfl⟩
  · exact save_events_code s base pc 5 (by decide) e h


theorem arg_events_loans (base : Address) (start n : Nat) (bound : start+n ≤ 8) :
    ∀ e ∈ argEvents base start n, e.read = none ∧ e.write = none ∧ ∃ i : Site, e.pc = sitePC base i := by
  induction n generalizing start with
  | zero => simp [argEvents]
  | succ n ih =>
    intro e h
    simp only [argEvents,List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨rfl,rfl,⟨7+start,by omega⟩,?_⟩
      rfl
    · exact ih (start+1) (by omega) e h

end Discv5.SessionPut.ARM64
