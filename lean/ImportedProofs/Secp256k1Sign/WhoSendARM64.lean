import ImportedProofs.Secp256k1Sign.WhoOutbound
import Equal.Discv5SendPacketARM64

namespace Discv5.OnWhoareyou.ARM64
open SendMessage (Layout Queue queue_header)
open Arm64
open Discv5.Baseline
open Discv5.SendPacket.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {wire : ByteArray} {l : Layout} {i : SendMessage.Input} {s : State}

structure QueueArgs (s : State) (l : Layout) (i : SendMessage.Input) (wire : ByteArray) : Prop where
  buffer : Action.ARM64.buffer s = l.actions.base
  capacity : Action.ARM64.capacity s = i.capacity
  used : Action.ARM64.used s = i.used
  packet : packetLength s = wire.size
  bytes : SendPacket.ARM64.Inputs s i.destination i.padding wire

theorem queue_args (v : l.Valid i) (udp : i.destination.wellFormed)
    (queue : Queue s.mem l i) (ok : Outbound s.mem l wire)
    (work : s.readReg64 .x0 = l.scratch.base)
    (dest : s.readReg64 .x1 = l.endpoint.base) :
    QueueArgs s l i wire := by
  have buf : Action.ARM64.buffer s = l.actions.base := by
    unfold Action.ARM64.buffer Action.ARM64.scratchField
    rw [work]
    exact queue.ptr
  obtain ⟨capacity,used⟩ := queue_header v queue
  have area : byteList s = l.output.base := by
    unfold byteList scratch
    rw [work]
    rfl
  obtain ⟨len,body⟩ := ok.readback
  have length : packetLength s = wire.size := by
    unfold packetLength lengthField
    rw [area]
    have little : wire.size < 2^64 :=
      Nat.lt_of_le_of_lt ok.limit (by decide)
    exact (congrArg BitVec.toNat len).trans
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt little))
  refine ⟨buf,?_,?_,length,udp,?_,length.symm,?_⟩
  · unfold Action.ARM64.capacity
    rw [buf]
    exact capacity
  · unfold Action.ARM64.used Action.ARM64.countField
    rw [buf]
    exact used
  · intro k
    unfold endpoint
    rw [dest]
    exact queue.endpoint k
  · intro k hk
    unfold input
    rw [area,getElem!_pos _ k hk]
    exact body k (by simpa only [Array.length_toList,ByteArray.size] using hk)

theorem send_pair {actual : Nat} {u : State}
    {k : SendMessage.Input} {payload : ByteArray}
    (a : QueueArgs s l i wire) (b : QueueArgs u l k payload)
    (left : Entry actual s) (right : Entry actual u)
    (pub : SamePublic s u) :
    ∃ t v xs, Completed s t xs ∧ Completed u v xs ∧
      xs.length ≤ executionBound s ∧
      Result s t i.destination i.padding wire ∧ Result u v k.destination k.padding payload := by
  have eq := ARM64.discv5_send_packet.equal
  obtain ⟨t,xs,run,limit,_⟩ := eq.termination actual s left
  obtain ⟨v,ys,other,_⟩ := eq.termination actual u right
  have same := eq.publicTrace actual s u t v xs ys left right pub run other
  subst ys
  exact ⟨t,v,xs,run,other,limit,
    eq.reference actual s t xs _ _ _ left a.bytes run,
    eq.reference actual u v xs _ _ _ right b.bytes other⟩

end Discv5.OnWhoareyou.ARM64
