import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket
variable {α : Type}

/-- Record the stamp on entry to the handler. The allocation scan after a
    miss cannot expire a second set of records. -/
def Part.effectsAt (i : Input) : Part α → List Effect
  | .dispatch k => [.refresh k (i.now + 1),
      .dispatch (HandleMessage.reference (plaintext i k).data.toList)]
  | .scan .probe => (probe i).cleared.map Effect.expire
  | .create k => [.issue k (ChallengeNew.reference (mint i))]
  | .send k issue => [.respond k (enqueue i (outgoing i k issue))]
  | _ => []

theorem Route.commits (r : Route α) {i : Input} (dec : Decoded i) :
    (r.parts i).flatMap (Part.effectsAt i) = effects i (reference i) := by
  have endEffects : (r.finish (reference i)).flatMap (Part.effectsAt i) =
      effects i (reference i) := by
    cases ref : reference i with
    | authenticated k clear =>
      obtain ⟨_,_,rfl⟩ := (dispatch_iff dec clear).mp ref
      rfl
    | reuse k =>
      simp only [finish,probe,send,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        Part.effectsAt,List.nil_append,List.append_nil,outgoing,Bool.false_eq_true,
        if_false,effects,enqueue_eq]
    | create k =>
      obtain ⟨_,miss,_⟩ := (create_iff dec).mp ref
      simp only [finish,probe,allocate,create,send,List.flatMap_cons,
        List.flatMap_nil,Part.effectsAt,List.nil_append,List.append_nil,outgoing,if_true,
        effects,allocation_preserves miss,enqueue_eq,List.cons_append]
  rw [parts,List.flatMap_append]
  cases session i with
  | none => exact endEffects
  | some k =>
    simp only [start,decrypt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      Part.effectsAt,List.nil_append,endEffects]

end Discv5.OnMessagePacket
