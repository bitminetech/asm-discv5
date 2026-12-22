import ImportedProofs.Secp256k1Sign.WhoOutbound

namespace Discv5.OnWhoareyou

open Crypto.Baseline (Address Region)
open PacketEncode.Layout (WellLocated)
open Arm64 (Memory)
open SendMessage (Layout Within queueRecord queueUsed reservation Published offset_aligned
  offset_within offsets_apart)

variable {l : Layout} {i : SendMessage.Input} {m n : Memory} {wire : ByteArray}

def sendLength (wire : ByteArray) := SendPacket.length wire.size

def enqueue (i : SendMessage.Input) (wire : ByteArray) :=
  SendPacket.reference i.capacity i.used i.destination i.padding wire

theorem send_extent (ok : Outbound m l wire) :
    56 + wire.size ≤ sendLength wire ∧
    sendLength wire < 56 + wire.size + 8 ∧
    sendLength wire % 8 = 0 ∧ sendLength wire ≤ 1336 := by
  have limit := ok.limit
  unfold sendLength SendPacket.length SendPacket.dataOffset
  omega

theorem queue_short
    (short : i.capacity - 24 - i.used < sendLength wire) : enqueue i wire = none := by
  unfold sendLength at short
  rw [enqueue,SendPacket.reference,Action.reference_short short]
  rfl

theorem queue_fits
    (room : sendLength wire ≤ i.capacity - 24 - i.used) :
    enqueue i wire = some ⟨reservation i (sendLength wire),i.destination,i.padding,wire⟩ := by
  unfold sendLength at room
  rw [enqueue,SendPacket.reference,Action.reference_fits room]
  rfl

theorem queue_record_region (v : l.Valid i) (ok : Outbound m l wire)
    (room : sendLength wire ≤ i.capacity - 24 - i.used) :
    let record := queueRecord l i (sendLength wire)
    WellLocated record ∧ Within record l.actions ∧ (queueUsed l).Disjoint record ∧
    24 + (reservation i (sendLength wire)).usedAfter ≤ i.capacity ∧
    (reservation i (sendLength wire)).usedAfter % 8 = 0 := by
  have space := v.capacity
  have bound : 24 + i.used + sendLength wire ≤ l.actions.bytes := by rw [v.queue]; omega
  have aligned := v.aligned.2
  obtain ⟨size,_,mul,_⟩ := send_extent ok
  have pos : 0 < sendLength wire := by omega
  refine ⟨offset_aligned v.actions bound pos (by omega),offset_within v.actions.1 bound pos,
    offsets_apart v.actions.1 (by omega) bound (by decide) pos,?_,?_⟩
  · change 24 + (i.used + sendLength wire) ≤ i.capacity
    omega
  · change (i.used + sendLength wire) % 8 = 0
    omega

def QueueResult (m n : Memory) (l : Layout) (i : SendMessage.Input) (wire : ByteArray) : Prop :=
  match enqueue i wire with
  | none => PacketEncode.SameBytes m n l.actions
  | some r => Published n l i r ∧ ∀ p, l.actions.Contains p → ¬(queueUsed l).Contains p →
      ¬(queueRecord l i r.reservation.length).Contains p → n.read8 p = m.read8 p

theorem queue_preserved {t : Memory} (prior : PacketEncode.SameBytes m n l.actions)
    (result : QueueResult n t l i wire) : QueueResult m t l i wire := by
  unfold QueueResult at *
  cases e : enqueue i wire <;> rw [e] at result
  · exact prior.trans result
  · exact ⟨result.1,fun p h u r => (result.2 p h u r).trans (prior.byte p h)⟩

end Discv5.OnWhoareyou
