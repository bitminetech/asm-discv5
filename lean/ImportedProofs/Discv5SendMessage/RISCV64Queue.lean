import ImportedProofs.Discv5SendMessage.RISCV64Find
import Requirements.Discv5SendPacketRISCV64

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.SendPacket.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

structure QueueArgs (s : Machine) (p : Placement) (l : Layout) (i : Input) : Prop where
  buffer : Action.RISCV64.buffer p s = l.actions.base
  capacity : Action.RISCV64.capacity p s = i.capacity
  used : Action.RISCV64.used p s = i.used
  packet : packetLength p s = (wire i (material i)).size
  bytes : SendPacket.RISCV64.Inputs p s i.destination i.padding (wire i (material i))

theorem queue_args (v : l.Valid i) (udp : i.destination.wellFormed)
    (queue : Queue (ramView p s) l i) (ok : PacketReady (ramView p s) l i)
    (work : Action.RISCV64.argScratch s = l.scratch.base)
    (dest : targetPointer s = l.endpoint.base) :
    QueueArgs s p l i := by
  have buf : Action.RISCV64.buffer p s = l.actions.base := by
    unfold Action.RISCV64.buffer Action.RISCV64.readWord Action.RISCV64.scratchField
    rw [← view_word,work]
    exact queue.ptr
  obtain ⟨capacity,used⟩ := queue_header v queue
  have area : byteList s = l.output.base := by
    unfold byteList
    rw [work]
    rfl
  obtain ⟨len,body⟩ := packet_readback ok
  have length : packetLength p s = (wire i (material i)).size := by
    unfold packetLength lengthField
    rw [← view_word,area]
    have little : (wire i (material i)).size < 2^64 :=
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

end Discv5.SendMessage.RISCV64
