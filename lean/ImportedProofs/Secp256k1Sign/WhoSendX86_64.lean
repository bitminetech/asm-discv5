import ImportedProofs.Secp256k1Sign.WhoOutbound
import Equal.Discv5SendPacketX86_64

namespace Discv5.OnWhoareyou.X86_64
open SendMessage (Layout Queue queue_header)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.SendPacket.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {wire : ByteArray} {l : Layout} {i : SendMessage.Input} {s : Cpu}

structure QueueArgs (s : Cpu) (l : Layout) (i : SendMessage.Input) (wire : ByteArray) : Prop where
  buffer : Action.X86_64.buffer s = l.actions.base
  capacity : Action.X86_64.capacity s = i.capacity
  used : Action.X86_64.used s = i.used
  packet : packetLength s = wire.size
  bytes : SendPacket.X86_64.Inputs s i.destination i.padding wire

theorem queue_args (v : l.Valid i) (udp : i.destination.wellFormed)
    (queue : Queue (byteView s.mem) l i) (ok : Outbound (byteView s.mem) l wire)
    (work : s.regs.rdi = l.scratch.base)
    (dest : s.regs.rsi = l.endpoint.base) :
    QueueArgs s l i wire := by
  have buf : Action.X86_64.buffer s = l.actions.base := by
    unfold Action.X86_64.buffer Action.X86_64.scratchField
    rw [byteView_read64,work]
    exact queue.ptr
  obtain ⟨capacity,used⟩ := queue_header v queue
  have area : packetBase s = l.output.base := by
    unfold packetBase
    rw [work]
    rfl
  obtain ⟨len,body⟩ := ok.readback
  have length : packetLength s = wire.size := by
    unfold packetLength lengthField
    rw [byteView_read64,area]
    have little : wire.size < 2^64 :=
      Nat.lt_of_le_of_lt ok.limit (by decide)
    exact (congrArg BitVec.toNat len).trans
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt little))
  refine ⟨buf,?_,?_,length,udp,?_,length.symm,?_⟩
  · unfold Action.X86_64.capacity
    rw [byteView_read64,buf]
    exact capacity
  · unfold Action.X86_64.used Action.X86_64.countField
    rw [byteView_read64,buf]
    exact used
  · intro k
    unfold endpoint
    rw [dest]
    exact queue.endpoint k
  · intro k hk
    unfold input
    rw [area,getElem!_pos _ k hk]
    exact body k (by simpa only [Array.length_toList,ByteArray.size] using hk)

theorem send_pair {g : SendPacket.X86_64.Grants} {actual : Nat} {u : Cpu}
    {k : SendMessage.Input} {payload : ByteArray}
    (a : QueueArgs s l i wire) (b : QueueArgs u l k payload)
    (left : Entry g actual s) (right : Entry g actual u)
    (pub : SamePublic s u) :
    ∃ t v xs, Completed s t xs ∧ Completed u v xs ∧
      xs.length ≤ 2740 ∧
      Result s t i.destination i.padding wire ∧ Result u v k.destination k.padding payload := by
  have eq := X86_64.discv5_send_packet.equal
  obtain ⟨t,xs,run,limit,_⟩ := eq.termination g actual s left
  obtain ⟨v,ys,other,_⟩ := eq.termination g actual u right
  have same := eq.publicTrace g actual s u t v xs ys left right pub run other
  subst ys
  exact ⟨t,v,xs,run,other,limit,
    eq.reference g actual s t xs _ _ _ left a.bytes run,
    eq.reference g actual u v xs _ _ _ right b.bytes other⟩

end Discv5.OnWhoareyou.X86_64
