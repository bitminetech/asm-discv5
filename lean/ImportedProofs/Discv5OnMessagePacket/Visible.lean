import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket

/-- Only a successfully authenticated message enters the handler's public
    input. The random key, session keys and rejected plaintext are private. -/
structure Visible (i j : Input) : Prop where
  length : i.packet.size = j.packet.size
  capacity : i.capacity = j.capacity
  found : session i = session j
  tag : ∀ k, session i = some k → (authenticated i k ↔ authenticated j k)
  message : ∀ k, session i = some k → authenticated i k → plaintext i k = plaintext j k
  lookup : NoKey i → (probe i).selected = (probe j).selected
  allocation : NoKey i → (probe i).selected = none → (allocate i).selected = (allocate j).selected

variable {i j : Input} {k : Nat}

theorem Visible.status (same : Visible i j) (a : Decoded i) (b : Decoded j)
    (hit : session i = some k) : (attempt i k).1 = 0 ↔ (attempt j k).1 = 0 := by
  by_cases ok : authenticated i k
  · rw [opened a ok,opened b ((same.tag k hit).mp ok)]
  · rw [rejected a ok,rejected b (mt (same.tag k hit).mpr ok)]

theorem Visible.decision (same : Visible i j) (a : Decoded i) (b : Decoded j) :
    reference i = reference j := by
  by_cases failed : NoKey i
  · have other : NoKey j := by
      rcases failed with miss | ⟨k,hit,bad⟩
      · exact .inl (same.found.symm.trans miss)
      · exact .inr ⟨k,same.found.symm.trans hit,mt (same.tag k hit).mpr bad⟩
    rw [fallback a failed,fallback b other,challenge,challenge,← same.lookup failed]
    cases selected : (probe i).selected with
    | some => rfl
    | none => rw [same.allocation failed selected]
  cases hit : session i with
  | none => exact (failed (.inl hit)).elim
  | some k =>
    have ok : authenticated i k := Classical.byContradiction (fun h => failed (.inr ⟨k,hit,h⟩))
    rw [(dispatch_path a hit ok).1,
      (dispatch_path b (same.found.symm.trans hit) ((same.tag k hit).mp ok)).1,
      same.message k hit ok]

variable {α : Type} {r : Route α}

theorem decryption_hit (used : Part.decrypt k ∈ r.parts i) : session i = some k := by
  unfold Route.parts at used
  cases hit : session i <;> cases ref : reference i <;>
    simp [hit,ref,Route.start,Route.finish,Route.dispatch,Route.decrypt,Route.probe,
      Route.allocate,Route.create,Route.send] at used <;> exact congrArg some used.symm

theorem dispatch_decision (used : Part.dispatch k ∈ r.parts i) :
    ∃ bytes, reference i = .authenticated k bytes := by
  unfold Route.parts at used
  cases hit : session i <;> cases ref : reference i <;>
    simp [hit,ref,Route.start,Route.finish,Route.dispatch,Route.decrypt,Route.probe,
      Route.allocate,Route.create,Route.send] at used <;> subst k <;> exact ⟨_,rfl⟩

end Discv5.OnMessagePacket
