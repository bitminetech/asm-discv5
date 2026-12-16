import ImportedProofs.Discv5PacketEncode.Stages

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Arm64 (Memory)
open Segment (Inside)

set_option maxHeartbeats 2600000

variable {l : Layout} {f : Frame} {image : Address → Prop} {i : Input} {a : Authdata}
    {m n : Memory} {j : Fin 8}

structure MaskReady (m : Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop
    extends HeaderReady m l i a where
  capacity : m.read64 l.packet.base = BitVec.ofNat 64 l.packet.bytes
  data : MaskData m l f i a

theorem PlainSlots.fill (start : PlainSlots m l f i a) (w : Workspace l f i image)
    (sizes : Buffers l i a)
    (run : WriteFrame l f image m n ⟨Segment.plain.dst l f i a,(Segment.plain.count i a).toNat⟩)
    (copied : Bytes n (Segment.plain.dst l f i a) (Segment.plain.data i a).data.toList) :
    MaskReady n l f i a := by
  have sub := (Segment.loan w.valid w.stack w.header w.packet sizes .plain).target
  have keep := WriteFrame.retained (j := 2) run sub
  have here := start.toStaged.retain w sizes keep
  have other : SameBytes m n f.masked := (keep.ranges w).2.2 3 (by decide) (by decide)
  have desc : Descriptor n f.plain.base 520 (plainHeader i a).size := by
    apply start.plain.preserved
    intro k hk
    have fit : f.plain.Valid := (w.stack.area_address 2).2.1
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ fit k
      (by change k < 520; omega)
    refine run.unchanged _ (.inr (.inl ((w.stack.area_address 2).2.2 _ hit)))
      (fun h => w.stack.area_disjoint (j := 2) (k := 1) (by decide) _ ⟨hit,h⟩) ?_
    have bound : 24 + (Segment.plain.count i a).toNat ≤ f.plain.bytes := by
      rw [(Segment.counts sizes).2.2]
      have h := sizes.shortBound
      rw [sizes.clearLen] at h
      change 24 + (plainHeader i a).size ≤ 520
      omega
    have apart := SameBytes.disjoint_slices (u := 0) (x := 24) fit (by decide) bound
    simp only [BitVec.add_zero] at apart
    intro problem
    exact apart _ ⟨Crypto.ARM64.Imported.caller_region_contains_offset _
      (descriptor_inside _ fit (by change 24 ≤ 520; decide)).1 k hk,problem⟩
  exact ⟨here.ready,here.args.capacity,mask_data here.args.toInputBytes
    (other.descriptor (by change 24 ≤ 520; decide) start.mask) (desc.encode copied)⟩

structure Masked (m : Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop
    extends HeaderReady m l i a where
  capacity : m.read64 l.packet.base = BitVec.ofNat 64 l.packet.bytes
  mask : EncodedByteList m f.masked.base (maskList i a)

theorem MaskReady.masked (start : MaskReady m l f i a) (w : Workspace l f i image)
    (sizes : Buffers l i a) (keep : Retained l f image 3 m.read8 n.read8)
    (result : EncodedByteList n f.masked.base (maskList i a)) :
    Masked n l f i a :=
  ⟨start.toHeaderReady.retained w sizes keep,
    ((keep.ranges w).2.1.first w.valid.packetRoom).trans start.capacity,result⟩

theorem Masked.publish (start : Masked m l f i a) (w : Workspace l f i image)
    (sizes : Buffers l i a) (run : WriteFrame l f image m n ⟨l.packet.base,24⟩)
    (words : Descriptor n l.packet.base l.packet.bytes (resultBytes i a).size) :
    WireStart n l f i a := by
  have frame : WriteFrame l f image m n (packetWrite l 0 24) := by
    simpa only [packetWrite,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using run
  obtain ⟨header,_,kept⟩ := frame.packet_write w sizes start.toHeaderReady
    (by have := sizes.packet_room; omega)
  exact ⟨header,words,kept.list sizes.mask le_rfl start.mask⟩

structure SealReady (m : Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop
    extends PacketPrefix m l i a where
  data : SealData m l f i a

theorem PacketPrefix.init_seal (start : PacketPrefix m l i a)
    (w : Workspace l f i image) (sizes : Buffers l i a)
    (run : WriteFrame l f image m n ⟨f.ciphertext.base,24⟩)
    (desc : Descriptor n f.ciphertext.base 1304 0) : SealReady n l f i a := by
  have keep := WriteFrame.descriptor_retained (j := 4) run w.stack (by change 24 ≤ 1304; decide)
  have ready := start.retained w sizes keep
  exact ⟨ready,ready.toHeaderReady.seal desc⟩

end Discv5.PacketEncode
