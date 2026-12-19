import ImportedProofs.Discv5OnHandshake.Itinerary

namespace Discv5.OnHandshake

variable {α : Type} (r : Plan α) (i : Input)

/-- The native marker clear immediately follows session installation.
    Routing is optional and always precedes handler invocation. -/
def Port.effectsAt (i : Input) (d : Decision) : Port → List Effect
  | .probe => (OnHandshake.probe i).cleared.map Effect.expire
  | .put => match d with
    | .accepted j _ keys _ => [.install (selected i) (payload i keys), .consume j]
    | _ => []
  | .add => match d with
    | .accepted _ src _ _ => routing i src
    | _ => []
  | .dispatch => match d with
    | .accepted _ _ _ clear => [.dispatch (HandleMessage.reference clear.data.toList)]
    | _ => []
  | _ => []

theorem resolution_cases :
    resolution i = [.node] ∨ resolution i = [.decode] ∨ resolution i = [.decode,.equal] := by
  unfold resolution
  split
  · exact .inl rfl
  · split
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)

theorem itinerary_bound : (itinerary i).Nodup ∧ (itinerary i).length ≤ 11 := by
  unfold itinerary
  cases reference i with
  | accepted j src keys clear =>
    cases src <;> rcases resolution_cases i with h|h|h <;> simp only [h,following,deliverCalls,List.cons_append,List.nil_append] <;> decide +kernel
  | _ =>
    rcases resolution_cases i with h|h|h <;> simp only [h,following,List.cons_append,List.nil_append] <;> decide +kernel

theorem resolution_silent (d : Decision) : (resolution i).flatMap (Port.effectsAt i d) = [] := by
  rcases resolution_cases i with h|h|h <;> rw [h] <;> rfl

theorem following_commit (d : Decision) : (following d).flatMap (Port.effectsAt i d) = commit i d := by
  cases d with
  | accepted j src keys clear => cases src <;> rfl
  | _ => rfl

theorem Plan.effects_eq :
    ((r.parts i).filterMap Part.port).flatMap (Port.effectsAt i (reference i)) = effects i := by
  rw [r.itinerary_eq, effects, itinerary, List.flatMap_cons]
  generalize reference i = d
  refine congrArg (fun xs : List Effect => (probe i).cleared.map Effect.expire ++ xs) ?_
  rw [← following_commit]
  cases d with
  | missing => rfl
  | _ => dsimp only; rw [List.flatMap_append,resolution_silent,List.nil_append]

end Discv5.OnHandshake
