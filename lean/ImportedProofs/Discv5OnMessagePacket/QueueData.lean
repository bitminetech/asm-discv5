import ImportedProofs.Discv5OnMessagePacket.Record

namespace Discv5.OnMessagePacket

open Arm64 (Memory)
open SendMessage (Layout Within disjoint_flip)
open Crypto.Baseline (Region)
open PacketEncode (SameBytes)

structure QueueData (l : Layout) (i : Input) (m : Memory) : Prop where
  address : m.read64 (l.scratch.base+16) = l.actions.base
  capacity : (m.read64 l.actions.base).toNat = i.capacity
  used : (m.read64 (l.actions.base+16#64)).toNat = i.used

structure QueueBounds (l : Layout) (i : Input) : Prop where
  size : l.actions.bytes = i.capacity
  fits : 24 + i.used ≤ i.capacity
  aligned : i.used % 8 = 0

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}

theorem queue_data (v : l.Valid d) (capacity : d.capacity = i.capacity)
    (used : d.used = i.used) (queue : SendMessage.Queue m l d) :
    QueueData l i m ∧ QueueBounds l i := by
  have cap := v.capacityFits
  have room := v.capacity
  refine ⟨⟨queue.ptr,?_,?_⟩,v.queue.trans capacity,by omega,by rw [← used]; exact v.aligned.2⟩
  · rw [queue.capacity,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap,capacity]
  · change (m.read64 (l.actions.base+16)).toNat = i.used
    rw [queue.used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),used]

theorem QueueData.preserved (data : QueueData l i m) (v : l.Valid d)
    (work : SameBytes m n l.scratch) (queue : SameBytes m n l.actions) : QueueData l i n := by
  have room := v.room
  have size := v.queue
  have fits := v.capacity
  refine ⟨(work.word 16 (by omega)).trans data.address,?_,?_⟩
  · rw [queue.first (by omega),data.capacity]
  · rw [queue.word 16 (by omega),data.used]

theorem QueueData.scanned (data : QueueData l i m) (v : l.Valid d)
    (keep : ScanFrame l m n) : QueueData l i n :=
  data.preserved v (keep.scratch v) (keep.actions v)

def workArea (l : Layout) : Region := ⟨l.scratch.base,65536⟩

theorem work_area (v : l.Valid d) : Within (workArea l) l.scratch := by
  have sub := SendMessage.offset_within v.scratch.1 (off := 0) (n := 65536) v.room (by decide)
  simpa only [Layout.atOffset,BitVec.add_zero,workArea] using sub

theorem field_alignment (v : l.Valid d) : (l.scratch.base+16).toNat % 8 = 0 := by
  have room := v.room
  exact (SendMessage.offset_aligned v.scratch (off := 16) (n := 8)
    (by omega) (by decide) (by decide)).2

theorem queue_shape (b : QueueBounds l i) :
    (⟨l.actions.base,i.capacity⟩ : Region) = l.actions := by
  rw [← b.size]

end Discv5.OnMessagePacket
