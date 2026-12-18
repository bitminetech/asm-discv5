import ImportedProofs.Discv5OnMessagePacket.Response

namespace Discv5.OnMessagePacket

variable {i : Input} {j : Nat}

theorem session_match (hit : session i = some j) :
    SessionFind.qualifies (extend i.peer) (extend i.address) (i.sessions j) = true := by
  have found (start n : Nat)
      (h : SessionFind.search i.sessions (extend i.peer) (extend i.address) start n = some j) :
      SessionFind.qualifies (extend i.peer) (extend i.address) (i.sessions j) = true := by
    induction n generalizing start with
    | zero => contradiction
    | succ n ih =>
      rw [SessionFind.search] at h
      split at h
      · cases h; assumption
      · exact ih _ h
  exact found 0 SessionFind.slotCount hit

theorem dispatch_path (d : Decoded i) (hit : session i = some j)
    (auth : authenticated i j) :
    reference i = .authenticated j (plaintext i j) ∧
    effects i (reference i) = [.refresh j (i.now + 1),
      .dispatch (HandleMessage.reference (plaintext i j).data.toList)] := by
  have eq : reference i = .authenticated j (plaintext i j) := by
    rw [reference,hit]
    simp only [opened d auth]
  exact ⟨eq,by rw [eq]; rfl⟩

def NoKey (i : Input) :=
  session i = none ∨ ∃ j, session i = some j ∧ ¬ authenticated i j

theorem fallback (d : Decoded i) (failed : NoKey i) : reference i = challenge i := by
  rcases failed with miss | ⟨j,hit,bad⟩
  · rw [reference,miss]
  · rw [reference,hit]
    simp only [rejected d bad]

theorem dispatch_iff (d : Decoded i) (bytes : ByteArray) :
    reference i = .authenticated j bytes ↔
      session i = some j ∧ authenticated i j ∧ bytes = plaintext i j := by
  constructor
  · intro h
    have impossible (fail : NoKey i) : False := by
      rw [fallback d fail,challenge] at h
      split at h <;> contradiction
    cases s : session i with
    | none => exact False.elim (impossible (.inl s))
    | some k =>
      by_cases ok : authenticated i k
      · rw [(dispatch_path d s ok).1] at h
        cases h
        exact ⟨rfl,ok,rfl⟩
      · exact False.elim (impossible (.inr ⟨k,s,ok⟩))
  · rintro ⟨s,ok,rfl⟩
    exact (dispatch_path d s ok).1

theorem reuse_iff (d : Decoded i) :
    reference i = .reuse j ↔ NoKey i ∧ (probe i).selected = some j := by
  by_cases fail : NoKey i
  · rw [fallback d fail, challenge]
    cases (probe i).selected <;> simp [fail]
  · obtain ⟨k,s⟩ := Option.ne_none_iff_exists'.mp (fun h => fail (.inl h))
    have ok : authenticated i k := by
      exact Classical.byContradiction (fun bad => fail (.inr ⟨k,s,bad⟩))
    rw [(dispatch_path d s ok).1]
    simp [fail]

theorem create_iff (d : Decoded i) :
    reference i = .create j ↔ NoKey i ∧ (probe i).selected = none ∧
      (allocate i).selected = some j := by
  by_cases fail : NoKey i
  · obtain ⟨k,s,_⟩ := allocation i
    rw [fallback d fail,challenge]
    cases (probe i).selected <;> simp [fail,s]
  · obtain ⟨k,s⟩ := Option.ne_none_iff_exists'.mp (fun h => fail (.inl h))
    have ok : authenticated i k :=
      Classical.byContradiction (fun bad => fail (.inr ⟨k,s,bad⟩))
    rw [(dispatch_path d s ok).1]
    simp [fail]

end Discv5.OnMessagePacket
