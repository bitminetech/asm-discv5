import ImportedProofs.Discv5SendMessage.Prepared

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)

variable {l : Layout} {i : Input} {r m n t : Memory} {status : Word}

structure Functional (l : Layout) (i : Input) (r t : Memory) : Prop where
  nonce : Bytes t l.nonce.base (reference i).nonce.toList
  state : StateChange l r t (reference i).next (reference i).update
  actions : QueueResult r t l i

theorem encode_failed (v : l.Valid i) (input : AtEncoder l i r m)
    (after : Dispatch l i m n status) (bad : status ≠ 0) : Functional l i r n :=
  ⟨after.nonce,input.state.preserved v after.state,
    queue_preserved input.stable (after.failed bad).2⟩

theorem encode_sent (v : l.Valid i) (input : AtEncoder l i r m)
    (after : Dispatch l i m n 0) (actions : QueueResult n t l i)
    (state : SameBytes n t l.stateArea) (scratch : SameBytes n t l.scratch) :
    Functional l i r t := by
  have room := v.room
  have nonce : SameBytes n t l.nonce := scratch.slice (off := 1216) (len := 12) (by omega)
  exact ⟨nonce.initial_bytes (by change (reference i).nonce.toList.length ≤ 12; simp) after.nonce,
    input.state.preserved v (after.state.trans state),queue_preserved (input.stable.trans after.old) actions⟩

theorem Published.preserved {record : SendPacket.Send}
    (valid : l.Valid i) (packet : PacketReady m l i) (hit : (reference i).send = some record)
    (published : Published n l i record) (stable : SameBytes n t l.actions) :
    Published t l i record := by
  have fits : sendLength i ≤ i.capacity - 24 - i.used := by
    by_contra h
    rw [queue_short packet (Nat.lt_of_not_le h)] at hit
    contradiction
  have eq := (queue_fits packet fits).symm.trans hit
  cases eq
  have used := stable.inside (d := queueUsed l) (queue_used_region valid).2
  have kept := stable.inside (d := queueRecord l i (sendLength i)) (queue_record_region valid packet fits).2.1
  have enough := (send_extent packet).1
  have size : (queueRecord l i (sendLength i)).bytes = sendLength i := rfl
  obtain ⟨count,front,ep,len,bytes,padding⟩ := published
  refine ⟨(used.first (Nat.le_refl 8)).trans count,?_,?_,(kept.word 48 (by omega)).trans len,?_,?_⟩
  · intro k hk
    exact (kept.octet k (by omega)).trans (front k hk)
  · intro k
    exact (kept.octet (16+k.val) (by omega)).trans (ep k)
  · intro k hk
    change k < (wire i (material i)).size at hk
    exact (kept.octet (56+k) (by omega)).trans (bytes k hk)
  · intro k lo hi
    exact (kept.octet k hi).trans (padding k lo hi)

theorem queue_forward (valid : l.Valid i) (ready : (reference i).send ≠ none → PacketReady m l i)
    (actions : QueueResult r n l i) (stable : SameBytes n t l.actions) : QueueResult r t l i := by
  unfold QueueResult at actions ⊢
  cases hit : (reference i).send <;> rw [hit] at actions
  · exact actions.trans stable
  · exact ⟨actions.1.preserved valid (ready (by simp [hit])) hit stable,
      fun q h free outside => (stable.byte q h).trans (actions.2 q h free outside)⟩

end Discv5.SendMessage
