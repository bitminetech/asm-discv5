import Reference.Discv5LookupAdvance

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)

/-- The two native counters count outstanding requests and deferred
    candidates. Both must vanish before the lookup can be retired. -/
structure Scan where
  tried : List Candidate
  accepted : List Candidate
  outstanding : Nat
  deferred : Nat

def scan (pending room : Nat) : List Candidate → Scan
  | [] => ⟨[],[],pending,0⟩
  | c :: rest =>
    if pending < 3 then
      match room with
      | 0 =>
        let next := scan pending 0 rest
        {next with tried := c :: next.tried, deferred := next.deferred + 1}
      | n+1 =>
        let next := scan (pending + 1) n rest
        {next with tried := c :: next.tried, accepted := c :: next.accepted}
    else
      let next := scan pending room rest
      {next with deferred := next.deferred + 1}

theorem scan_order (pending room : Nat) (xs : List Candidate) :
    (scan pending room xs).tried = trials pending room xs ∧
    (scan pending room xs).accepted = selected pending room xs := by
  induction xs generalizing pending room with
  | nil => simp [scan,trials,selected]
  | cons c xs ih =>
    by_cases spare : pending < 3
    · cases room with
      | zero =>
        have pos : 0 < 3 - pending := by omega
        obtain ⟨a,b⟩ := ih pending 0
        simp [scan,spare,a,b,trials,selected,pos]
      | succ n =>
        obtain ⟨a,b⟩ := ih (pending+1) n
        have cap : 3 - pending = 3 - (pending+1) + 1 := by omega
        simp only [scan,if_pos spare,a,b,trials,selected,cap,List.take_succ_cons,
          Nat.succ_lt_succ_iff]
        split <;> simp_all
    · obtain ⟨a,b⟩ := ih pending room
      have full : 3 - pending = 0 := by omega
      simp [scan,spare,a,b,trials,selected,full]

theorem scan_counters (pending room : Nat) (xs : List Candidate) :
    (scan pending room xs).outstanding = pending + (scan pending room xs).accepted.length ∧
    (scan pending room xs).deferred + (scan pending room xs).accepted.length = xs.length := by
  induction xs generalizing pending room with
  | nil => simp [scan]
  | cons c xs ih =>
    by_cases spare : pending < 3
    · cases room with
      | zero =>
        have h := ih pending 0
        simp only [scan,if_pos spare,List.length_cons]
        omega
      | succ n =>
        have h := ih (pending+1) n
        simp only [scan,if_pos spare,List.length_cons]
        omega
    · have h := ih pending room
      simp only [scan,if_neg spare,List.length_cons]
      omega

theorem finish_iff (pending room : Nat) (xs : List Candidate) :
    ((scan pending room xs).outstanding = 0 ∧ (scan pending room xs).deferred = 0) ↔
      pending = 0 ∧ xs = [] := by
  obtain ⟨p,q⟩ := scan_counters pending room xs
  rw [← List.length_eq_zero_iff]
  omega

theorem limits (pending room : Nat) (xs : List Candidate) :
    (scan pending room xs).outstanding ≤ max pending 3 ∧
    (scan pending room xs).accepted.length ≤ room ∧
    (scan pending room xs).tried.length ≤ xs.length := by
  rw [(scan_counters pending room xs).1,(scan_order pending room xs).2,
    (scan_order pending room xs).1]
  unfold selected trials
  split <;> simp only [List.length_take] <;> omega

theorem distances_fit (i : Input) (c : Candidate) (slot : Option (Fin 32)) :
    (attempt i c slot).count.toNat ≤ 3 := by
  let d := LogDistance.reference i.target c.peer.id
  have bound : (LookupDistances.distances d).length ≤ 3 := by
    simp only [LookupDistances.distances,List.length_cons,List.length_take]
    omega
  change (BitVec.ofNat 64 (LookupDistances.distances d).length).toNat ≤ 3
  exact Nat.le_trans (Nat.mod_le _ _) bound

theorem tag_fields (j : Fin 4) :
    (tag j).setWidth 8 = 3 ∧ (tag j).extractLsb' 8 8 = 1 ∧
      (tag j).extractLsb' 16 8 = BitVec.ofNat 8 j.val := by
  exact (show ∀ k : Fin 4, (tag k).setWidth 8 = 3 ∧ (tag k).extractLsb' 8 8 = 1 ∧
    (tag k).extractLsb' 16 8 = BitVec.ofNat 8 k.val by decide +kernel) j

end Discv5.LookupAdvance
