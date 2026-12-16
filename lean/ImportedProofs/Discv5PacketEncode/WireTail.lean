import ImportedProofs.Discv5PacketEncode.ReadViews

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Arm64 (Memory)

set_option maxHeartbeats 2200000

/-- The two outputs are assembled in different buffers. After the clear
    header has been built, it remains unchanged through publication. -/
structure HeaderReady (m : Memory) (l : Layout) (i : Input) (a : Authdata) : Prop where
  input : InputBytes m l i
  aad : EncodedByteList m l.output.base (aadList i a)

structure PacketPrefix (m : Memory) (l : Layout) (i : Input) (a : Authdata) : Prop
    extends HeaderReady m l i a where
  descriptor : Descriptor m l.packet.base l.packet.bytes (resultBytes i a).size
  iv : Bytes m (l.packet.base + 24#64) i.iv.toList
  mask : Bytes m (l.packet.base + 40#64) (maskedHeader i a).data.toList

structure Outputs (m : Memory) (l : Layout) (i : Input) (a : Authdata) : Prop
    extends HeaderReady m l i a where
  wire : EncodedByteList m l.packet.base (wireList l i a)

variable {m n : Memory} {l : Layout} {f : Frame} {i : Input} {a : Authdata}
  {image : Address → Prop} {slot : Fin 8}

def packetPart (l : Layout) (len : Nat) : Region := ⟨l.packet.base,len⟩

theorem Buffers.packet_room (sizes : Buffers l i a) :
    24 + (resultBytes i a).size ≤ l.packet.bytes := by
  have payload : (resultBytes i a).size ≤ l.packet.bytes - 24 := sizes.wire.2.2.2
  have header : 24 ≤ l.packet.bytes := sizes.wire.2.2.1
  omega

theorem Buffers.prefix_room (sizes : Buffers l i a) :
    24 + (clear i a).size ≤ l.packet.bytes ∧
    40 + (maskedHeader i a).data.toList.length = 24 + (clear i a).size := by
  have room := sizes.packet_room
  rw [sizes.wireLen] at room
  rw [Array.length_toList]
  have same : (maskedHeader i a).data.size = (plainHeader i a).size := sizes.equalLen
  have len := sizes.clearLen
  omega

theorem SameBytes.packet_part {len : Nat} (same : SameBytes m n l.packet)
    (h : len ≤ l.packet.bytes) : SameBytes m n (packetPart l len) := by
  have portion := same.slice (off := 0) (len := len) (by omega)
  simpa only [packetPart,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using portion

theorem HeaderReady.preserved (start : HeaderReady m l i a)
    (valid : l.Valid i) (sizes : Buffers l i a)
    (read : ReadViews m n l) (output : SameBytes m n l.output) :
    HeaderReady n l i a :=
  ⟨start.input.preserved valid read,output.list sizes.aad le_rfl start.aad⟩

theorem HeaderReady.retained (start : HeaderReady m l i a) (w : Workspace l f i image)
    (sizes : Buffers l i a) (same : Retained l f image slot m.read8 n.read8) :
    HeaderReady n l i a :=
  ⟨start.input.preserved w.valid (same.inputs w),same.aad w sizes start.aad⟩

theorem HeaderReady.seal (start : HeaderReady m l i a)
    (desc : Descriptor m f.ciphertext.base 1304 0) : SealData m l f i a :=
  ⟨start.input.key,start.input.nonce,start.input.message,start.aad,desc.size⟩

theorem PacketPrefix.preserved (start : PacketPrefix m l i a)
    (sizes : Buffers l i a) (header : HeaderReady n l i a)
    (same : SameBytes m n (packetPart l (24 + (clear i a).size))) :
    PacketPrefix n l i a := by
  have endPos : 40 + (maskedHeader i a).data.toList.length = (packetPart l (24 + (clear i a).size)).bytes :=
    sizes.prefix_room.2
  refine ⟨header,same.descriptor (by omega) start.descriptor,?_,?_⟩
  · exact same.bytes 24 (by rw [Vector.length_toList]; omega) start.iv
  · exact same.bytes 40 endPos.le start.mask

theorem PacketPrefix.retained (start : PacketPrefix m l i a) (w : Workspace l f i image)
    (sizes : Buffers l i a) (same : Retained l f image slot m.read8 n.read8) :
    PacketPrefix n l i a :=
  start.preserved sizes (start.toHeaderReady.retained w sizes same)
    ((same.ranges w).2.1.packet_part sizes.prefix_room.1)

theorem PacketPrefix.finish (start : PacketPrefix m l i a) (sizes : Buffers l i a)
    (body : i.flag ≠ 1 → Bytes m (Segment.sealedBody.dst l f i a) (payload i a).data.toList) :
    Outputs m l i a :=
  ⟨start.toHeaderReady,WireBytes.encoded
    ⟨start.descriptor,start.iv,start.mask,body⟩ sizes⟩

theorem PacketPrefix.challenge (start : PacketPrefix m l i a) (sizes : Buffers l i a)
    (who : i.flag = 1) : Outputs m l i a :=
  ⟨start.toHeaderReady,WireBytes.encoded
    ⟨start.descriptor,start.iv,start.mask,fun h => False.elim (h who)⟩ sizes⟩

theorem PacketPrefix.sealed (start : PacketPrefix m l i a) (sizes : Buffers l i a)
    (header : HeaderReady n l i a)
    (same : SameBytes m n (packetPart l (24 + (clear i a).size)))
    (copied : Bytes n (l.packet.base + 24#64 + BitVec.ofNat 64 (clear i a).size) (payload i a).data.toList) :
    Outputs n l i a :=
  let result := start.preserved sizes header same
  ⟨header,WireBytes.encoded ⟨result.descriptor,result.iv,result.mask,fun _ => copied⟩ sizes⟩

end Discv5.PacketEncode
