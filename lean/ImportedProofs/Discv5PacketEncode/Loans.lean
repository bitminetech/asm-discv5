import ImportedProofs.Discv5PacketEncode.Publication

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (EncodedByteList)

namespace Bytes

theorem vector {m : Arm64.Memory} {b : Address} {n : Nat} {xs : Vector UInt8 n}
    (data : Bytes m b xs.toList) (j : Fin n) :
    m.read8 (b + BitVec.ofNat 64 j.val) = xs[j].toBitVec := by
  have inside : j.val < xs.toList.length := by rw [Vector.length_toList]; exact j.isLt
  simpa only [Vector.getElem_toList] using data j.val inside

theorem mask_key {m : Arm64.Memory} {b : Address} {d : NodeId}
    (data : Bytes m b d.toList) (j : Fin 16) :
    m.read8 (b + BitVec.ofNat 64 j.val) = (maskingKey d)[j.val].toBitVec := by
  have inside : j.val < 32 := Nat.lt_trans j.isLt (by decide)
  simpa only [maskingKey, Vector.getElem_ofFn] using data.vector ⟨j.val,inside⟩

end Bytes

/-- Memory needed at the CTR call after copying the clear header suffix. -/
structure MaskData (m : Arm64.Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop where
  dest : Bytes m l.dest i.destination.toList
  iv : Bytes m l.head i.iv.toList
  input : EncodedByteList m f.plain.base (plainList i a)
  capacity : m.read64 f.masked.base = 520#64

/-- Memory needed at the GCM call. The full unmasked header is authenticated. -/
structure SealData (m : Arm64.Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop where
  key : Bytes m l.key i.key.toList
  iv : Bytes m (l.head + 16#64) i.nonce.toList
  input : EncodedByteList m l.message.base (l.messageList i)
  aad : EncodedByteList m l.output.base (aadList i a)
  capacity : m.read64 f.ciphertext.base = 1304#64

variable {m : Arm64.Memory} {l : Layout} {f : Frame} {i : Input} {a : Authdata}

theorem mask_data (inputs : InputBytes m l i) (desc : Descriptor m f.masked.base 520 0)
    (plain : EncodedByteList m f.plain.base (plainList i a)) : MaskData m l f i a :=
  ⟨inputs.destination,inputs.iv,plain,desc.size⟩

theorem seal_data (inputs : InputBytes m l i) (desc : Descriptor m f.ciphertext.base 1304 0)
    (header : ClearBytes m l i a) : SealData m l f i a :=
  ⟨inputs.key,inputs.nonce,inputs.message,header.encoded.1,desc.size⟩

end Discv5.PacketEncode
