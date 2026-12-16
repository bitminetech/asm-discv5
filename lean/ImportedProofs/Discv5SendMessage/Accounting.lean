import ImportedProofs.Discv5SendMessage.Finish
import ImportedProofs.Discv5SendMessage.CommonView

namespace Discv5.SendMessage
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)
open Crypto.Baseline (Address)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {l : Layout} {i k : Input} {m n : Memory}

def required (i : Input) := SendPacket.length (87 + (material i).message.size)

def Offered (i : Input) : Prop :=
  (material i).message.size ≤ 1193 ∧ required i ≤ i.capacity - 24 - i.used

def action (i : Input) : SendPacket.Send :=
  ⟨reservation i (required i),i.destination,i.padding,wire i (material i)⟩

theorem offer (h : Offered i) : (reference i).send = some (action i) := by
  have size := (encoded i _ h.1).2
  have room := h.2
  unfold required at room
  rw [queue_result i h.1,SendPacket.reference,size,Action.reference_fits room]
  rfl

theorem absent (h : ¬Offered i) : (reference i).send = none := by
  by_cases fit : (material i).message.size ≤ 1193
  · have short : i.capacity - 24 - i.used < required i :=
      Nat.lt_of_not_le fun room => h ⟨fit,room⟩
    unfold required at short
    rw [queue_result i fit,SendPacket.reference,(encoded i _ fit).2,Action.reference_short short]
    rfl
  · exact not_queued i (Nat.lt_of_not_le fit)

structure Delivery (l : Layout) (i : Input) (n : Memory) : Prop where
  wireSize : (action i).packet.size = 87 + (material i).message.size
  packetBound : (action i).packet.size ≤ 1280
  starts : (action i).reservation.offset = 24 + i.used
  reservationSize : (action i).reservation.length = SendPacket.length (action i).packet.size
  record : Within (queueRecord l i (required i)) l.actions
  disjoint : (queueUsed l).Disjoint (queueRecord l i (required i))
  aligned : (action i).reservation.usedAfter % 8 = 0
  room : 24 + (action i).reservation.usedAfter ≤ i.capacity
  published : Published n l i (action i)

theorem delivered (v : l.Valid i) (h : Offered i) (r : QueueResult m n l i) :
    Delivery l i n := by
  unfold QueueResult at r
  rw [offer h] at r
  have len : (action i).packet.size = 87 + (material i).message.size := (encoded i _ h.1).2
  have fit := h.1
  have size : 56 + (87 + (material i).message.size) ≤ required i ∧
      required i % 8 = 0 := by
    unfold required SendPacket.length SendPacket.dataOffset
    omega
  have bounds := v.capacity
  have room := h.2
  have limit : 24+i.used+required i ≤ l.actions.bytes := by rw [v.queue]; omega
  have aligned := v.aligned.2
  refine ⟨len,by omega,rfl,?_,offset_within v.actions.1 limit (by omega),
    offsets_apart v.actions.1 (by omega) limit (by decide) (by omega),?_,?_,r.1⟩
  · rw [len]
    rfl
  · change (i.used + required i) % 8 = 0
    omega
  · change 24 + (i.used + required i) ≤ i.capacity
    omega

structure Accounted (l : Layout) (i : Input) (m n : Memory) : Prop where
  commits : StateChange l m n (reference i).next (reference i).update
  enough : (material i).message.size ≤ 1193 → 1336 ≤ i.capacity - 24 - i.used → Offered i
  sent : Offered i → (reference i).send = some (action i) ∧ Delivery l i n
  skipped : ¬Offered i → (reference i).send = none ∧ SameBytes m n l.actions
  old : QueueResult m n l i

theorem account (v : l.Valid i) (out : Functional l i m n) : Accounted l i m n := by
  refine ⟨out.state,?_,fun h => ⟨offer h,delivered v h out.actions⟩,?_,out.actions⟩
  · intro fit room
    refine ⟨fit,?_⟩
    unfold required SendPacket.length SendPacket.dataOffset
    omega
  · intro missing
    have r := out.actions
    unfold QueueResult at r
    rw [absent missing] at r
    exact ⟨absent missing,r⟩

theorem choices_offer (same : PublicChoice i k) : Offered i ↔ Offered k := by
  unfold Offered required
  rw [same.size,same.capacity,same.used]

end Discv5.SendMessage
