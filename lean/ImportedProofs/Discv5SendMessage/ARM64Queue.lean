import ImportedProofs.Discv5SendMessage.ARM64Find
import Requirements.Discv5SendPacketARM64

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.SendPacket.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : State}

structure QueueArgs (s : State) (l : Layout) (i : Input) : Prop where
  buffer : Action.ARM64.buffer s = l.actions.base
  capacity : Action.ARM64.capacity s = i.capacity
  used : Action.ARM64.used s = i.used
  packet : packetLength s = (wire i (material i)).size
  bytes : SendPacket.ARM64.Inputs s i.destination i.padding (wire i (material i))

theorem queue_args (v : l.Valid i) (udp : i.destination.wellFormed)
    (queue : Queue s.mem l i) (ok : PacketReady s.mem l i)
    (work : s.readReg64 .x0 = l.scratch.base)
    (dest : s.readReg64 .x1 = l.endpoint.base) :
    QueueArgs s l i := by
  have buf : Action.ARM64.buffer s = l.actions.base := by
    unfold Action.ARM64.buffer Action.ARM64.scratchField
    rw [work]
    exact queue.ptr
  obtain ⟨capacity,used⟩ := queue_header v queue
  have area : byteList s = l.output.base := by
    unfold byteList scratch
    rw [work]
    rfl
  obtain ⟨len,body⟩ := packet_readback ok
  have length : packetLength s = (wire i (material i)).size := by
    unfold packetLength lengthField
    rw [area]
    have little : (wire i (material i)).size < 2^64 :=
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

end Discv5.SendMessage.ARM64
