import ImportedProofs.Secp256k1Sign.WhoAnswered
import ImportedProofs.Secp256k1Sign.WhoQueue

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open RequestDispatch (marker cell)
open SendMessage (Published queueRecord queueUsed)
open RequestsResend (Counts Round History)

set_option maxHeartbeats 3200000
set_option maxRecDepth 38000

theorem published_kept {m n t : Memory} {l : SendMessage.Layout} {i : SendMessage.Input}
    {wire : ByteArray} {record : SendPacket.Send} (valid : l.Valid i) (packet : Outbound m l wire)
    (hit : enqueue i wire = some record) (published : Published n l i record)
    (stable : PacketEncode.SameBytes n t l.actions) : Published t l i record := by
  have fits : sendLength wire ≤ i.capacity - 24 - i.used := by
    by_contra h
    rw [queue_short (Nat.lt_of_not_le h)] at hit
    contradiction
  cases Option.some.inj ((queue_fits fits).symm.trans hit)
  have used := stable.inside (SendMessage.queue_used_region valid).2
  have kept := stable.inside (queue_record_region valid packet fits).2.1
  have enough := (send_extent packet).1
  have size : (queueRecord l i (sendLength wire)).bytes = sendLength wire := rfl
  obtain ⟨count,front,ep,len,bytes,padding⟩ := published
  refine ⟨(used.first (Nat.le_refl 8)).trans count,?_,?_,(kept.word 48 (by omega)).trans len,?_,?_⟩
  · exact fun k hk => (kept.octet k (by omega)).trans (front k hk)
  · exact fun k => (kept.octet (16+k.val) (by omega)).trans (ep k)
  · intro k hk
    change k < wire.size at hk
    exact (kept.octet (56+k) (by omega)).trans (bytes k hk)
  · exact fun k lo hi => (kept.octet k hi).trans (padding k lo hi)

structure Receipt (i : Input) (j : Fin 32) (m : Memory) : Prop where
  answered : marker m i.layout j.val = 2
  challenge : PacketEncode.Bytes m (request i j.val + 112) (nonce i).toList
  deadline : m.read64 (request i j.val + 128) = i.send.now + 1000
  fixed : ∀ b < 152, b < 112 ∨ (125 ≤ b ∧ b < 128) ∨ 136 ≤ b →
    m.read8 (cell i.layout j b) = i.mem.read8 (cell i.layout j b)

variable {i : Input} {j : Fin 32} {keys : SessionKeys} {m n t : Memory} {code : Address → Prop}

theorem Answered.receipt {input : SendMessage.Input} (h : Answered i j m) (count : Counts i.layout i.mem)
    (round : Round i.layout code j m n input 32) :
    Receipt i j n ∧ History i.layout code m (RequestsResend.reference i.mem i.layout input (request i j.val)) n := by
  obtain ⟨steps,_,stable,_⟩ := round.result
  refine ⟨⟨(RequestDispatch.marker_same stable).trans h.answered,
    stable.bytes 112 (by change 112 + (nonce i).toList.length ≤ 152; rw [Vector.length_toList]; decide) h.challenge,
    (stable.word 128 (by change 128 + 8 ≤ 152; decide)).trans h.deadline,
    fun b hb gap => (stable.octet b hb).trans (h.fixed b hb gap)⟩,?_⟩
  rw [← h.toResendView.emissions count input]
  exact steps

def deliveries (i : Input) (j : Fin 32) (keys : SessionKeys) (out : PacketEncode.Output) :=
  RequestsResend.reference i.mem i.layout (resendInput i keys (enqueue i.send out.wire)) (request i j.val)

structure Delivered (i : Input) (j : Fin 32) (keys : SessionKeys) (out : PacketEncode.Output)
    (code : Address → Prop) (m n : Memory) : Prop where
  queue : QueueResult i.mem m i.layout i.send out.wire
  first : Receipt i j n
  rest : History i.layout code m (deliveries i j keys out) n

theorem delivery {out : PacketEncode.Output} {buf : Memory} (v : i.layout.Valid i.send)
    (ready : Outbound buf i.layout out.wire) (prior : QueueResult i.mem t i.layout i.send out.wire)
    (same : PacketEncode.SameBytes t m i.layout.actions) (answer : Answered i j m)
    (count : Counts i.layout i.mem)
    (round : Round i.layout code j m n (resendInput i keys (enqueue i.send out.wire)) 32) :
    Delivered i j keys out code m n := by
  obtain ⟨receipt,history⟩ := answer.receipt count round
  refine ⟨?_,receipt,history⟩
  unfold QueueResult at prior ⊢
  cases sent : enqueue i.send out.wire <;> rw [sent] at prior
  · exact prior.trans same
  · exact ⟨published_kept v ready sent prior.1 same,
      fun p hit unused away => (same.byte p hit).trans (prior.2 p hit unused away)⟩

theorem successful {pub : Vector UInt8 33} {sig : ByteArray}
    (w : waiting i = some j.val) (key : publicKey (ephemeral i) = some pub)
    (derived : DeriveKeys.reference (derivation i j.val) = some keys)
    (sign : IDSign.reference (signing i pub) = .ok sig) {out : PacketEncode.Output}
    (enc : PacketEncode.reference (packet i j.val pub keys sig) = .ok out) :
    route i = .packet (older i) true ∧ reference i =
      [.advance (afterKey i),.install (selected i) (installation i keys),
       .advance (afterIV i),.advance (afterNonce i)] ++
      (enqueue i.send out.wire).toList.map Effect.send ++
      [.answered j.val (nonce i) (i.send.now + 1000),.resend (deliveries i j keys out)] := by
  rw [route_packet w key derived sign,signed w key derived sign,finish,enc]
  exact ⟨rfl,rfl⟩

end Discv5.OnWhoareyou
