import Reference.Discv5OnMessagePacket

namespace Discv5.OnMessagePacket

set_option maxHeartbeats 880000
set_option maxRecDepth 24000

variable {i : Input} {j : Nat}

theorem session_bound (hit : session i = some j) : j < 256 := by
  have bounded (n start : Nat)
      (h : SessionFind.search i.sessions (extend i.peer) (extend i.address) start n = some j) :
      j < start + n := by
    induction n generalizing start with
    | zero => contradiction
    | succ n ih =>
      rw [SessionFind.search] at h
      split at h
      · cases h
        omega
      · have := ih _ h
        omega
  exact bounded SessionFind.slotCount 0 hit

open ChallengeFind (Slot Result remember expired search)

def Ranked (index : Nat) (spare : Option (Nat × Word)) :=
  (∀ x, spare = some x → x.1 < index) ∧ (spare = none → index = 0)

theorem ranked_next {index : Nat} {spare : Option (Nat × Word)}
    (before : Ranked index spare) (word : Word) :
    Ranked (index+1) (remember spare index word) := by
  rcases spare with _ | ⟨k,tag⟩
  · exact ⟨fun x h => by cases h; exact Nat.lt_succ_self _,by simp [remember]⟩
  · have low := before.1 _ rfl
    rw [remember]
    split
    · exact ⟨fun x h => by cases h; exact Nat.lt_succ_self _,by simp⟩
    · exact ⟨fun x h => by cases h; exact Nat.lt_succ_of_lt low,by simp⟩

structure ValidScan (any : Word) (index n : Nat) (r : Result) : Prop where
  bound : ∀ j, r.selected = some j → j < index + n
  total : any ≠ 0 → 0 < index + n → ∃ j, r.selected = some j
  visited : ∀ k ∈ r.cleared, index ≤ k ∧ k < index + n

theorem ValidScan.advance {any : Word} {index n : Nat} {r : Result}
    (next : ValidScan any (index+1) n r) :
    ValidScan any index (n+1) r ∧ ValidScan any index (n+1) ⟨r.selected,index :: r.cleared⟩ := by
  have eq : index + (n+1) = index+1 + n := by omega
  have advanced : ValidScan any index (n+1) r := by
    refine ⟨by rw [eq]; exact next.bound,by rw [eq]; exact next.total,?_⟩
    intro k hk
    have := next.visited k hk
    omega
  refine ⟨advanced,advanced.bound,advanced.total,?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl | h
  · exact ⟨Nat.le_refl _,by omega⟩
  · exact advanced.visited k h

theorem scan (slots : Nat → Slot) (peer address : Nat → Byte) (now any : Word)
    (n index : Nat) (spare : Option (Nat × Word)) (before : Ranked index spare) :
    ValidScan any index n (search slots peer address now any n index spare) := by
  induction n generalizing index spare with
  | zero =>
    rw [search]
    refine ⟨?_,?_,by simp⟩
    · intro k hit
      change (if any = 0 then none else spare.map Prod.fst) = some k at hit
      split at hit
      · contradiction
      · obtain ⟨x,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact before.1 x eq
    · intro use positive
      rcases spare with _|x
      · have := before.2 rfl
        omega
      · exact ⟨x.1,by simp; exact use⟩
  | succ n ih =>
    rw [search]
    dsimp only
    split
    · exact (ih _ _ (ranked_next before 0)).advance.2
    · split
      · refine ⟨?_,fun _ _ => ⟨index,rfl⟩,by simp⟩
        intro k h
        cases h
        omega
      · exact (ih _ _ (ranked_next before (slots index).sent)).advance.1

theorem probe_valid (i : Input) : ValidScan 0 0 32 (probe i) :=
  scan _ _ _ _ _ _ _ none ⟨by simp,fun _ => rfl⟩

theorem allocate_valid (i : Input) : ValidScan 1 0 32 (allocate i) :=
  scan _ _ _ _ _ _ _ none ⟨by simp,fun _ => rfl⟩

theorem allocation (i : Input) :
    ∃ j, (allocate i).selected = some j ∧ j < 32 := by
  obtain ⟨j,h⟩ := (allocate_valid i).total (by decide) (by decide)
  exact ⟨j,h,(allocate_valid i).bound _ h⟩

end Discv5.OnMessagePacket
