import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket
open SendMessage (Every)

theorem Route.owned {α : Type} (r : Route α) {ok : α → Prop} {i : Input}
    (dec : Decoded i) (start : Every ok r.enter) (call : ∀ port, Every ok (r.call port))
    (key : Every ok r.key) (tag : Every ok r.tag)
    (stamp : ∀ k, k < 256 → Every ok (r.stamp k))
    (join : Every ok r.joinHandler) (slot : Every ok r.slot) (leave : Every ok r.leave) :
    Every ok ((r.parts i).flatMap Part.localOps) := by
  have tail : Every ok ((r.finish (reference i)).flatMap Part.localOps) := by
    cases eq : reference i with
    | authenticated k bytes =>
      have small := session_bound ((dispatch_iff dec bytes).mp eq).1
      simp only [finish,dispatch,List.flatMap_cons,List.flatMap_nil,Part.localOps,
        List.nil_append,List.append_nil]
      exact (stamp k small).append ((call .dispatch).append (join.append leave))
    | reuse k =>
      simp only [finish,probe,send,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        Part.localOps,List.nil_append,List.append_nil]
      exact ((call .probe).append slot).append ((call .send).append leave)
    | create k =>
      simp only [finish,probe,allocate,create,send,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,Part.localOps,List.nil_append,List.append_nil]
      exact ((call .probe).append slot).append ((call .allocate).append
        ((call .create).append ((call .send).append leave)))
  rw [parts,List.flatMap_append]
  apply Every.append
  · simp only [Route.start,List.flatMap_cons,List.flatMap_nil,Part.localOps,
      List.nil_append,List.append_nil]
    exact start.append ((call .session).append key)
  cases session i with
  | none => exact tail
  | some k =>
    simp only [decrypt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      Part.localOps,List.nil_append,List.append_nil]
    exact ((call .decrypt).append tag).append tail

end Discv5.OnMessagePacket
