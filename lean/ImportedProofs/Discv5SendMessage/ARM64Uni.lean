import ImportedProofs.Discv5SendMessage.ARM64Stream

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


variable {c : Context l i code} {t u : State}

theorem Step.unique {b : Block} {x y : Event}
    (first : Step c b s x t) (other : Step c b s y u) : t = u ∧ x = y := by
  cases first with
  | body run len =>
    cases other with
    | body run' len' =>
      obtain ⟨eq,trace⟩ := run.segment_unique run' (len.trans len'.symm)
      exact ⟨eq,congrArg Event.body trace⟩
  | random entry run =>
    cases other with
    | random entry' run' =>
      have pair := Option.some.inj (run.symm.trans run')
      exact ⟨congrArg Prod.fst pair,congrArg Event.random (congrArg Prod.snd pair)⟩
  | copy entry run =>
    cases other with
    | copy _ run' =>
      obtain ⟨_,_,_,_,_,_,only,_⟩ := ARM64.discv5_copy.equal.termination _ entry
      obtain ⟨ends,events⟩ := only _ _ run
      obtain ⟨ends',events'⟩ := only _ _ run'
      exact ⟨ends.trans ends'.symm,congrArg Event.copy (events.trans events'.symm)⟩
  | find entry run =>
    cases other with
    | find _ run' =>
      obtain ⟨eq,trace⟩ := SessionFind.ARM64.Replay.unique run.1 run'.1 run.2.1 run'.2.1
      exact ⟨eq,congrArg Event.find trace⟩
  | storeBE _ run =>
    cases other with
    | storeBE _ run' =>
      obtain ⟨eq,_,trace⟩ := StoreBE.ARM64.retires_first_unique run.retires run'.retires
        run.returns run'.returns run.first run'.first
      exact ⟨eq,congrArg Event.storeBE trace⟩
  | encode entry run =>
    cases other with
    | encode entry' run' =>
      have paired := ARM64.discv5_packet_encode.equal.publicTrace.2.2
        _ _ _ _ _ _ _ _ _ _ _ _ _ entry entry' rfl rfl rfl _ _ _ _ run run'
      exact ⟨PacketEncode.ARM64.Execution.unique entry run run',congrArg Event.encode paired⟩
  | send entry run =>
    cases other with
    | send _ run' =>
      obtain ⟨_,_,_,_,only⟩ := ARM64.discv5_send_packet.equal.termination _ _ entry
      obtain ⟨ends,events⟩ := only _ _ run
      obtain ⟨ends',events'⟩ := only _ _ run'
      exact ⟨ends.trans ends'.symm,congrArg Event.send (events.trans events'.symm)⟩

theorem execution_unique {xs ys : List Event}
    (left : Execution c s xs t) (right : Execution c s ys u) : t = u ∧ xs = ys :=
  Chain.unique (step := Step c) (fun a b => a.unique b) left right

end Discv5.SendMessage.ARM64
