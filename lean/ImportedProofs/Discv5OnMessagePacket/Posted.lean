import ImportedProofs.Discv5OnMessagePacket.QueueData

namespace Discv5.OnMessagePacket
open SendMessage (Layout)
open SendMessage.Layout (atOffset)
open SendWhoareyou (Challenge)
open SendPacket (Send endpointOffset lengthOffset dataOffset)
open Arm64 (Memory)

def replyBody (l : Layout) (i : Input) := atOffset l.actions (Action.bufferHeader+i.used) 120
def replyCount (l : Layout) := atOffset l.actions 16 8

def Posted (l : Layout) (i : Input) (n : Memory) (r : Send) : Prop :=
  let dst := (replyBody l i).base
  n.read64 (replyCount l).base = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ k < endpointOffset, n.read8 (dst + BitVec.ofNat 64 k) = r.reservation.byte k) ∧
  (∀ k : Fin 32, n.read8 (dst + BitVec.ofNat 64 (endpointOffset+k.val)) =
    SendPacket.endpointBytes r.destination r.padding k) ∧
  n.read64 (dst + BitVec.ofNat 64 lengthOffset) = BitVec.ofNat 64 r.packet.size ∧
  (∀ k < r.packet.size, n.read8 (dst + BitVec.ofNat 64 (dataOffset+k)) = r.packet[k]!.toBitVec) ∧
  (∀ k, dataOffset+r.packet.size ≤ k → k < 120 → n.read8 (dst + BitVec.ofNat 64 k) = 0)

def ReplyResult (l : Layout) (i : Input) (c : Challenge) (m n : Memory) : Prop :=
  match enqueue i c with
  | none => PacketEncode.SameBytes m n l.actions
  | some r => Posted l i n r ∧ ∀ q, l.actions.Contains q → ¬(replyBody l i).Contains q →
      ¬(replyCount l).Contains q → n.read8 q = m.read8 q

variable {l : Layout} {i : Input} {c : Challenge} {m n t : Memory}

theorem ReplyResult.initial (prior : PacketEncode.SameBytes m n l.actions)
    (result : ReplyResult l i c n t) : ReplyResult l i c m t := by
  unfold ReplyResult at *
  cases h : enqueue i c <;> rw [h] at result
  · exact prior.trans result
  · exact ⟨result.1,fun q h b a => (result.2 q h b a).trans (prior.byte q h)⟩

theorem record_shape {r : Send} (hit : enqueue i c = some r) :
    r.reservation.offset = Action.bufferHeader + i.used ∧
    r.reservation.usedAfter = i.used + 120 ∧
    r.packet = c.wireBytes ∧ SendPacket.length r.packet.size = 120 ∧
    24 + i.used + 120 ≤ i.capacity := by
  unfold enqueue at hit
  split at hit
  · rename_i room
    cases hit
    change 120 ≤ i.capacity - 24 - i.used at room
    refine ⟨rfl,rfl,rfl,?_,by omega⟩
    change SendPacket.length c.wireBytes.size = _
    rw [SendWhoareyou.wire_size]
    decide
  · contradiction

theorem reply_fits {d : SendMessage.Input} (v : l.Valid d) (bounds : QueueBounds l i)
    {r : Send} (hit : enqueue i c = some r) :
    SendMessage.Within (replyBody l i) l.actions ∧ SendMessage.Within (replyCount l) l.actions ∧
      (replyCount l).Disjoint (replyBody l i) := by
  have size := bounds.size
  have room := (record_shape hit).2.2.2.2
  have fits : Action.bufferHeader + i.used + 120 ≤ l.actions.bytes := by
    unfold Action.bufferHeader
    omega
  exact ⟨SendMessage.offset_within v.actions.1 fits (by decide),
    SendMessage.offset_within v.actions.1 (by omega) (by decide),
    SendMessage.offsets_apart v.actions.1 (by unfold Action.bufferHeader; omega)
      fits (by decide) (by decide)⟩

end Discv5.OnMessagePacket
