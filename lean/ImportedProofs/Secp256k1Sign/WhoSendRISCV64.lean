import ImportedProofs.Secp256k1Sign.WhoEncodeRISCV64
import ImportedProofs.Secp256k1Sign.WhoOutbound
import Equal.Discv5SendPacketRISCV64

namespace Discv5.OnWhoareyou.RISCV64
open SendMessage (Layout Queue queue_header)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.SendPacket.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {wire : ByteArray} {l : Layout} {i : SendMessage.Input} {p : Placement} {s : Machine}

structure QueueArgs (s : Machine) (p : Placement) (l : Layout) (i : SendMessage.Input) (wire : ByteArray) : Prop where
  buffer : Action.RISCV64.buffer p s = l.actions.base
  capacity : Action.RISCV64.capacity p s = i.capacity
  used : Action.RISCV64.used p s = i.used
  packet : packetLength p s = wire.size
  bytes : SendPacket.RISCV64.Inputs p s i.destination i.padding wire

theorem queue_args (v : l.Valid i) (udp : i.destination.wellFormed)
    (queue : Queue (ramView p s) l i) (ok : Outbound (ramView p s) l wire)
    (work : Action.RISCV64.argScratch s = l.scratch.base)
    (dest : targetPointer s = l.endpoint.base) :
    QueueArgs s p l i wire := by
  have buf : Action.RISCV64.buffer p s = l.actions.base := by
    unfold Action.RISCV64.buffer Action.RISCV64.readWord Action.RISCV64.scratchField
    rw [← view_word,work]
    exact queue.ptr
  obtain ⟨capacity,used⟩ := queue_header v queue
  have area : byteList s = l.output.base := by
    unfold byteList
    rw [work]
    rfl
  obtain ⟨len,body⟩ := ok.readback
  have length : packetLength p s = wire.size := by
    unfold packetLength lengthField
    rw [← view_word,area]
    have little : wire.size < 2^64 :=
      Nat.lt_of_le_of_lt ok.limit (by decide)
    exact (congrArg BitVec.toNat len).trans
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt little))
  refine ⟨buf,?_,?_,length,udp,?_,length.symm,?_⟩
  · unfold Action.RISCV64.capacity Action.RISCV64.readWord
    rw [← view_word,buf]
    exact capacity
  · unfold Action.RISCV64.used Action.RISCV64.readWord Action.RISCV64.countField
    rw [← view_word,buf]
    exact used
  · intro k
    rw [dest]
    exact queue.endpoint k
  · intro k hk
    unfold recordLoan
    rw [area,getElem!_pos _ k hk]
    exact body k (by simpa only [Array.length_toList,ByteArray.size] using hk)

theorem send_pair {base : Address} {actual : Nat} {u : Machine}
    {k : SendMessage.Input} {payload : ByteArray}
    (a : QueueArgs s p l i wire) (b : QueueArgs u p l k payload)
    (left : Entry p actual s base) (right : Entry p actual u base)
    (pub : SamePublic p p s u) :
    ∃ t v xs, Completed base s t xs ∧ Completed base u v xs ∧
      xs.length ≤ 18000 ∧
      Result p s t i.destination i.padding wire ∧ Result p u v k.destination k.padding payload := by
  have eq := RISCV64.discv5_send_packet.equal
  obtain ⟨t,xs,run,limit,_⟩ := eq.termination p actual s base left
  obtain ⟨v,ys,other,_⟩ := eq.termination p actual u base right
  have same := eq.publicTrace p p actual actual s u base t v xs ys left right pub run other
  subst ys
  exact ⟨t,v,xs,run,other,limit,
    eq.reference p actual s base t xs _ _ _ left a.bytes run,
    eq.reference p actual u base v xs _ _ _ right b.bytes other⟩

end Discv5.OnWhoareyou.RISCV64
