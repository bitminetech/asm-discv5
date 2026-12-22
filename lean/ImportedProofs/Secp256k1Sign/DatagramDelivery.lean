import ImportedProofs.Secp256k1Sign.DatagramHold

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.HMACSHA256 (EncodedByteList)
open RecordBuild.Change (window)

set_option maxHeartbeats 3000000
set_option maxRecDepth 34000

/-- Scratch contents visible at the first instruction of any selected handler. -/
structure Delivered (b : Buffers) (i : Input) (d : Delivery) (m : Memory) : Prop where
  selected : reference i = some d
  stored : Stored b i m
  header : HeaderBytes m (b.scratch+136) d.header
  empty : EncodedByteList m (b.scratch+5472) ⟨1304,24,ByteArray.empty⟩

variable {b : Buffers} {i : Input} {d : Delivery} {m n : Memory}

theorem Delivered.sender (h : Delivered b i d m) (k : Fin 32) :
    window m.read8 (b.scratch+32) k.val = d.sender k := by
  rw [((delivery i d).mp h.selected).2.1]
  exact h.stored.sender k

theorem Delivered.packet (h : Delivered b i d m) :
    EncodedByteList m (b.scratch+8080) ⟨1304,24,d.packet⟩ := by
  rw [((delivery i d).mp h.selected).2.2]
  exact h.stored.packet

theorem delivered (yes : reference i = some d) (v : i.Valid)
    (stored : Stored b i m) (fields : HeaderBytes m (b.scratch+136) d.header) :
    Delivered b i d (reset m b.scratch) :=
  ⟨yes,stored.reset v,fields.preserved (SameHeader.reset m b.scratch)
    (PacketDecode.reference_bounds ((delivery i d).mp yes).1),reset_empty _ _⟩

def ScratchSame (b : Buffers) (m n : Memory) :=
  ∀ j < 65536, window n.read8 b.scratch j = window m.read8 b.scratch j

theorem ScratchSame.field (same : ScratchSame b m n) (a j : Nat) (fit : a+j < 65536) :
    window n.read8 (b.scratch + BitVec.ofNat 64 a) j =
    window m.read8 (b.scratch + BitVec.ofNat 64 a) j := by
  simpa only [window,BitVec.ofNat_add,← BitVec.add_assoc] using same (a+j) fit

theorem Delivered.preserved (v : i.Valid) (h : Delivered b i d m) (same : ScratchSame b m n) :
    Delivered b i d n := by
  have size := v.2
  have pre : Prefix m (b.scratch+5472) 0 := ⟨h.empty.1,h.empty.2,h.empty.3⟩
  have post := pre.preserved (n := n) (fun j hj => same.field 5472 j (by omega))
  have header : SameHeader m n (b.scratch+136) := fun j hj => same.field 136 j (by omega)
  refine ⟨h.selected,h.stored.preserved (fun j hj => same.field 32 j (by omega))
    (fun j hj => same.field 8080 j (by omega)),h.header.preserved header
    (PacketDecode.reference_bounds ((delivery i d).mp h.selected).1),
    post.size,post.start,post.count,?_⟩
  intro j
  exact (Nat.not_lt_zero _ j.isLt).elim

end Discv5.OnDatagram
