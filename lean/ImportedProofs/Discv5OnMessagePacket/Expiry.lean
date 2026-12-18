import ImportedProofs.Discv5OnMessagePacket.Scan

namespace Discv5.OnMessagePacket
open ChallengeFind (Slot Result search expired matchesID matchesEndpoint remember)

variable {i : Input} {j : Nat}
variable {slots : Nat → Slot} {peer address : Nat → Byte} {now : Word}

/-- A reused slot must still be live and match both sender components. -/
def Reusable (peer address : Nat → Byte) (now : Word) (slot : Slot) :=
  expired now slot = false ∧ slot.sent ≠ 0 ∧ matchesID peer slot = true ∧
    matchesEndpoint address slot = true

theorem lookup_hit {n start : Nat} {spare : Option (Nat × Word)}
    (hit : (search slots peer address now 0 n start spare).selected = some j) :
    Reusable peer address now (slots j) := by
  induction n generalizing start spare with
  | zero => simp [search] at hit
  | succ n ih =>
    rw [search] at hit
    dsimp only at hit
    split at hit
    · exact ih hit
    · rename_i live
      split at hit
      · rename_i yes
        cases hit
        obtain ⟨⟨occupied,id⟩,endpoint⟩ := Bool.and_eq_true_iff.mp yes |>.imp_left Bool.and_eq_true_iff.mp
        exact ⟨Bool.eq_false_iff.mpr live,bne_iff_ne.mp occupied,id,endpoint⟩
      · exact ih hit

theorem lookup_miss {n start : Nat} {spare : Option (Nat × Word)}
    (miss : (search slots peer address now 0 n start spare).selected = none)
    (low : start ≤ j) (high : j < start+n) :
    expired now (slots j) = true →
      j ∈ (search slots peer address now 0 n start spare).cleared := by
  induction n generalizing start spare with
  | zero => omega
  | succ n ih =>
    rw [search] at miss ⊢
    dsimp only at miss ⊢
    split at miss
    · rename_i stale
      rw [if_pos stale]
      by_cases eq : start = j
      · exact fun _ => List.mem_cons.mpr (.inl eq.symm)
      · exact fun h => List.mem_cons.mpr (.inr (ih miss (by omega) (by omega) h))
    · rename_i fresh
      rw [if_neg fresh]
      split at miss
      · contradiction
      · rename_i missing
        rw [if_neg missing]
        by_cases eq : start = j
        · subst j; exact fun h => False.elim (fresh h)
        · exact ih miss (by omega) (by omega)

theorem after_live (miss : (probe i).selected = none) (bound : j < 32) :
    expired i.now (afterProbe i j) = false := by
  unfold afterProbe
  split
  · simp [expired]
  · rename_i kept
    apply Bool.eq_false_iff.mpr
    exact fun h => kept (lookup_miss miss (Nat.zero_le _) bound h)

theorem no_clears {n start : Nat} (spare : Option (Nat × Word))
    (live : ∀ k, start ≤ k → k < start+n → expired now (slots k) = false) :
    (search slots peer address now 1 n start spare).cleared = [] := by
  induction n generalizing start spare with
  | zero => rfl
  | succ n ih =>
    rw [search]
    dsimp only
    rw [live start (Nat.le_refl _) (by omega),if_neg (by decide : ¬ false = true)]
    split
    · rfl
    · exact ih _ (fun k h h' => live k (by omega) (by omega))

theorem allocation_preserves (miss : (probe i).selected = none) :
    (allocate i).cleared = [] :=
  no_clears none (fun _ _ bound => after_live miss bound)

end Discv5.OnMessagePacket
