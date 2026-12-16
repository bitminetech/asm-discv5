import ImportedProofs.Discv5PacketEncode.WriteFrame

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Arm64 (Memory)
open Segment (Inside)

set_option maxHeartbeats 2300000

variable {l : Layout} {f : Frame} {image : Address → Prop} {i : Input} {a : Authdata}
    {m n : Memory} {off count : Nat}

/-- The descriptor is published first, followed in order by the IV,
    masked header, and optional ciphertext and tag. -/
structure WireStart (m : Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop
    extends HeaderReady m l i a where
  descriptor : Descriptor m l.packet.base l.packet.bytes (resultBytes i a).size
  mask : EncodedByteList m f.masked.base (maskList i a)

structure WithIV (m : Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop
    extends WireStart m l f i a where
  iv : Bytes m (l.packet.base + 24#64) i.iv.toList

def packetWrite (l : Layout) (off count : Nat) : Region :=
  ⟨l.packet.base + BitVec.ofNat 64 off,count⟩

theorem WriteFrame.packet_write (run : WriteFrame l f image m n (packetWrite l off count))
    (w : Workspace l f i image) (sizes : Buffers l i a) (ready : HeaderReady m l i a)
    (room : off + count ≤ l.packet.bytes) :
    HeaderReady n l i a ∧ SameBytes m n (packetPart l off) ∧ SameBytes m n f.masked := by
  have sub : Inside (packetWrite l off count) l.packet := Segment.slice w.valid.packet.1 room
  have visible : (packetPart l off).Disjoint (packetWrite l off count) := by
    have h := SameBytes.disjoint_slices (u := 0) (x := off) w.valid.packet.1
      (show 0 + off ≤ off by omega) room
    simpa only [packetPart,packetWrite,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h
  have separate := w.valid.statePrivate l.packet (by simp)
  exact ⟨run.header w (fun p h => .inr (.inr (sub.2 p h)))
    (fun p h => separate p ⟨h.1,sub.2 p h.2⟩) sizes ready,
    run.before_packet w (by omega) visible,
    run.stack_slot w.stack (j := 3) (by decide)
      (fun p h => w.packet p ⟨(w.stack.area_address 3).2.2 p h.1,sub.2 p h.2⟩)⟩

theorem WireStart.put_iv (start : WireStart m l f i a) (w : Workspace l f i image)
    (sizes : Buffers l i a)
    (run : WriteFrame l f image m n ⟨Field.wireIV.dst l,Field.wireIV.count.toNat⟩)
    (copied : Bytes n (Field.wireIV.dst l) (Field.wireIV.bytes i)) :
    WithIV n l f i a := by
  have room : 24 + 16 ≤ l.packet.bytes := by
    have len := sizes.prefix_room.1
    rw [sizes.clearLen] at len
    omega
  obtain ⟨header,before,kept⟩ := WriteFrame.packet_write (off := 24) (count := 16)
    run w sizes start.toHeaderReady room
  exact ⟨⟨header,before.descriptor le_rfl start.descriptor,
    kept.list sizes.mask le_rfl start.mask⟩,copied⟩

theorem WithIV.put_mask (start : WithIV m l f i a) (w : Workspace l f i image)
    (sizes : Buffers l i a)
    (run : WriteFrame l f image m n ⟨Segment.masked.dst l f i a,(Segment.masked.count i a).toNat⟩)
    (copied : Bytes n (Segment.masked.dst l f i a) (Segment.masked.data i a).data.toList) :
    PacketPrefix n l i a := by
  have room : 40 + (Segment.masked.count i a).toNat ≤ l.packet.bytes := by
    obtain ⟨cap,eq⟩ := sizes.prefix_room
    rw [Array.length_toList] at eq
    rw [(Segment.counts sizes).2.2]
    change 40 + (maskedHeader i a).data.size ≤ _
    exact eq.le.trans cap
  obtain ⟨header,before,_⟩ := WriteFrame.packet_write (off := 40)
    run w sizes start.toHeaderReady room
  refine ⟨header,before.descriptor (by simp [packetPart]) start.descriptor,?_,copied⟩
  exact before.bytes 24 (by rw [Vector.length_toList];simp [packetPart]) start.iv

theorem PacketPrefix.put_body (start : PacketPrefix m l i a) (w : Workspace l f i image)
    (sizes : Buffers l i a)
    (run : WriteFrame l f image m n
      ⟨Segment.sealedBody.dst l f i a,(Segment.sealedBody.count i a).toNat⟩)
    (copied : Bytes n (Segment.sealedBody.dst l f i a)
      (Segment.sealedBody.data i a).data.toList) : Outputs n l i a := by
  have room : 24 + (clear i a).size + (Segment.sealedBody.count i a).toNat ≤ l.packet.bytes := by
    have cap := sizes.packet_room
    rw [sizes.wireLen,← Nat.add_assoc] at cap
    rw [(Segment.counts sizes).2.2]
    exact cap
  have dest : Segment.sealedBody.dst l f i a =
      l.packet.base + BitVec.ofNat 64 (24 + (clear i a).size) := by
    rw [Segment.dst,BitVec.add_assoc,BitVec.ofNat_add]
  rw [dest] at run
  obtain ⟨header,before,_⟩ := WriteFrame.packet_write (off := 24 + (clear i a).size)
    run w sizes start.toHeaderReady room
  exact start.sealed sizes header before copied

end Discv5.PacketEncode
