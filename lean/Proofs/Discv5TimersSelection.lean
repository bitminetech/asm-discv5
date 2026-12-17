import Reference.Discv5Timers

namespace Discv5.Timers

variable {i : Input} {n j k : Nat}

/-- Earlier deadlines win, with the lower index winning every tie. -/
def First (i : Input) (n j : Nat) :=
  j < n ∧ (i.peer j).due i.now ∧
  ∀ k, k < n → (i.peer k).due i.now →
    (i.peer j).check.toNat ≤ (i.peer k).check.toNat ∧
    ((i.peer j).check = (i.peer k).check → j ≤ k)

def Selection (i : Input) (n : Nat) : Option Nat → Prop
  | none => ∀ j, j < n → ¬ (i.peer j).due i.now
  | some j => First i n j

theorem select_preserves {best : Option Nat} (h : Selection i n best) :
    Selection i (n+1) (select i best n) := by
  unfold select
  split
  · rename_i due
    cases best with
    | none =>
      change ∀ k, k < n → ¬ (i.peer k).due i.now at h
      refine ⟨by omega,due,fun k hk ok => ?_⟩
      have e : k = n := by
        have hn : ¬ k < n := fun lt => h k lt ok
        omega
      subst k
      exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
    | some j =>
      change First i n j at h
      obtain ⟨lt,live,least⟩ := h
      dsimp only
      split
      · rename_i earlier'
        unfold earlier at earlier'
        refine ⟨by omega,due,fun k hk ok => ?_⟩
        by_cases e : k = n
        · subst k
          exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
        have low := (least k (by omega) ok).1
        exact ⟨by omega, fun eq => by rw [eq] at earlier'; omega⟩
      · rename_i later
        unfold earlier at later
        refine ⟨by omega,live,fun k hk ok => ?_⟩
        by_cases e : k = n
        · subst k
          exact ⟨by omega,fun _ => by omega⟩
        exact least k (by omega) ok
  · rename_i skip
    have smaller : ∀ k, k < n+1 → (i.peer k).due i.now → k < n := by
      intro k hk ok
      have ne : k ≠ n := fun e => skip (e ▸ ok)
      omega
    cases best with
    | none =>
      change ∀ k, k < n → ¬ (i.peer k).due i.now at h
      exact fun k hk ok => h k (smaller k hk ok) ok
    | some j =>
      change First i n j at h
      exact ⟨Nat.lt_succ_of_lt h.1,h.2.1,fun k hk ok => h.2.2 k (smaller k hk ok) ok⟩

theorem oldest_correct (i : Input) (n : Nat) : Selection i n (oldest i n) := by
  induction n with
  | zero => exact fun j hj => (Nat.not_lt_zero j hj).elim
  | succ n ih => exact select_preserves ih

theorem selected_first (e : oldest i n = some j) : First i n j := by
  have h := oldest_correct i n
  rw [e] at h
  exact h

theorem no_selection (e : oldest i n = none) (lt : j < n) : ¬ (i.peer j).due i.now := by
  have h := oldest_correct i n
  rw [e] at h
  exact h j lt

end Discv5.Timers
