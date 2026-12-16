import ImportedProofs.Discv5SendMessage.Inputs

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open PacketEncode.Layout (WellLocated)
open Arm64 (Memory)
open Layout (atOffset)

variable {l : Layout} {i : Input} {m n : Memory}

def queueUsed (l : Layout) := atOffset l.actions 16 8
def queueRecord (l : Layout) (i : Input) (len : Nat) := atOffset l.actions (24+i.used) len
def reservation (i : Input) (len : Nat) : Action.Reservation :=
  ⟨24+i.used,len,i.used+len,SendPacket.kind⟩

def sendLength (i : Input) := SendPacket.length (wire i (material i)).size

theorem send_extent (ok : PacketReady m l i) :
    56 + (wire i (material i)).size ≤ sendLength i ∧
    sendLength i < 56 + (wire i (material i)).size + 8 ∧
    sendLength i % 8 = 0 ∧ sendLength i ≤ 1336 := by
  have limit := ok.limit
  unfold sendLength SendPacket.length SendPacket.dataOffset
  omega

theorem queue_short (ok : PacketReady m l i)
    (short : i.capacity - 24 - i.used < sendLength i) : (reference i).send = none := by
  unfold sendLength at short
  rw [ok.send,SendPacket.reference,Action.reference_short short]
  rfl

theorem queue_fits (ok : PacketReady m l i)
    (room : sendLength i ≤ i.capacity - 24 - i.used) :
    (reference i).send = some ⟨reservation i (sendLength i),i.destination,i.padding,wire i (material i)⟩ := by
  unfold sendLength at room
  rw [ok.send,SendPacket.reference,Action.reference_fits room]
  rfl

theorem queue_used_region (v : l.Valid i) :
    WellLocated (queueUsed l) ∧ Within (queueUsed l) l.actions := by
  have space : 16+8 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  exact ⟨offset_aligned v.actions space (by decide) (by decide),
    offset_within v.actions.1 space (by decide)⟩

theorem queue_record_region (v : l.Valid i) (ok : PacketReady m l i)
    (room : sendLength i ≤ i.capacity - 24 - i.used) :
    let record := queueRecord l i (sendLength i)
    WellLocated record ∧ Within record l.actions ∧ (queueUsed l).Disjoint record ∧
    24 + (reservation i (sendLength i)).usedAfter ≤ i.capacity ∧
    (reservation i (sendLength i)).usedAfter % 8 = 0 := by
  have space := v.capacity
  have bound : 24+i.used+sendLength i ≤ l.actions.bytes := by rw [v.queue]; omega
  have aligned := v.aligned.2
  obtain ⟨size,_,mul,_⟩ := send_extent ok
  have pos : 0 < sendLength i := by omega
  refine ⟨offset_aligned v.actions bound pos (by omega),offset_within v.actions.1 bound pos,
    offsets_apart v.actions.1 (by omega) bound (by decide) pos,?_,?_⟩
  · change 24 + (i.used + sendLength i) ≤ i.capacity
    omega
  · change (i.used + sendLength i) % 8 = 0
    omega

/-- The queue owner receives the endpoint with the caller's exact padding.
    Only the alignment tail after the wire payload is zero-filled. -/
def Published (n : Memory) (l : Layout) (i : Input) (r : SendPacket.Send) : Prop :=
  let dst := (queueRecord l i r.reservation.length).base
  n.read64 (queueUsed l).base = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ k < 16, n.read8 (dst + BitVec.ofNat 64 k) = r.reservation.byte k) ∧
  (∀ k : Fin 32, n.read8 (dst + BitVec.ofNat 64 (16+k.val)) =
    SendPacket.endpointBytes r.destination r.padding k) ∧
  n.read64 (dst + 48) = BitVec.ofNat 64 r.packet.size ∧
  (∀ k < r.packet.size, n.read8 (dst + BitVec.ofNat 64 (56+k)) = r.packet[k]!.toBitVec) ∧
  (∀ k, 56+r.packet.size ≤ k → k < SendPacket.length r.packet.size →
    n.read8 (dst + BitVec.ofNat 64 k) = 0)

def QueueResult (m n : Memory) (l : Layout) (i : Input) : Prop :=
  match (reference i).send with
  | none => PacketEncode.SameBytes m n l.actions
  | some r => Published n l i r ∧ ∀ p, l.actions.Contains p → ¬(queueUsed l).Contains p →
      ¬(queueRecord l i r.reservation.length).Contains p → n.read8 p = m.read8 p

theorem queue_preserved {t : Memory} (prior : PacketEncode.SameBytes m n l.actions)
    (result : QueueResult n t l i) : QueueResult m t l i := by
  unfold QueueResult at *
  cases e : (reference i).send <;> rw [e] at result
  · exact prior.trans result
  · exact ⟨result.1,fun p h u r => (result.2 p h u r).trans (prior.byte p h)⟩

end Discv5.SendMessage
