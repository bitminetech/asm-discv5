import ImportedProofs.Discv5PacketEncode.Memory
import ImportedProofs.Discv5PacketEncode.Areas

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Address)

variable {m : Arm64.Memory} {l : Layout} {i : Input} {a : Authdata}

/-- The native output descriptor publishes its count independently of
    the order in which the three payload segments are copied. -/
structure Descriptor (m : Arm64.Memory) (base : Address) (capacity count : Nat) : Prop where
  size : m.read64 base = BitVec.ofNat 64 capacity
  offset : m.read64 (base + 8#64) = 24#64
  length : m.read64 (base + 16#64) = BitVec.ofNat 64 count

theorem Descriptor.encode {base : Address} {cap : Nat} {bytes : ByteArray}
    (h : Descriptor m base cap bytes.size)
    (content : Bytes m (base + 24#64) bytes.data.toList) :
    EncodedByteList m base ⟨cap,24,bytes⟩ :=
  Bytes.encode content h.size h.offset h.length

/-- View of the unmasked data after the last authentication-data write. -/
structure ClearBytes (m : Arm64.Memory) (l : Layout) (i : Input) (a : Authdata) : Prop where
  descriptor : Descriptor m l.output.base 536 (clear i a).size
  iv : Bytes m (l.head + 552#64) i.iv.toList
  fixedFields : Bytes m (l.head + 568#64)
    [100,105,115,99,118,53,0,1,UInt8.ofNat i.flag.toNat]
  nonce : Bytes m (l.head + 577#64) i.nonce.toList
  authSize : Bytes m (l.head + 589#64)
    (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList
  auth : Bytes m (l.head + 591#64) (authBytes i a)

theorem ClearBytes.encoded (fields : ClearBytes m l i a) :
    EncodedByteList m l.output.base (aadList i a) ∧
    Bytes m (l.head + 568#64) (plainHeader i a).data.toList := by
  have plain : Bytes m (l.head + 568#64) (headerBytes i a) := by
    unfold headerBytes
    refine ((fields.fixedFields.append ?_).append ?_).append ?_
    · rw [BitVec.add_assoc]
      exact fields.nonce
    · rw [BitVec.add_assoc,List.length_append,Vector.length_toList]
      exact fields.authSize
    · simp only [BitVec.add_assoc,List.length_append,Vector.length_toList]
      exact fields.auth
  constructor
  · apply fields.descriptor.encode
    simp only [clear,List.toList_toArray,Layout.output,BitVec.add_assoc]
    have more := fields.iv.append (ys := headerBytes i a)
    rw [BitVec.add_assoc,Vector.length_toList] at more
    exact more plain
  · simpa only [plainHeader,List.toList_toArray] using plain

theorem ClearBytes.mask_input {f : Frame} (fields : ClearBytes m l i a)
    {out : Arm64.Memory} (desc : Descriptor out f.plain.base 520 (plainHeader i a).size)
    (copied : ∀ j, j < (plainHeader i a).size →
      out.read8 (f.plain.base + 24#64 + BitVec.ofNat 64 j) =
        m.read8 (l.head + 568#64 + BitVec.ofNat 64 j)) :
    EncodedByteList out f.plain.base (plainList i a) := by
  apply desc.encode
  apply fields.encoded.2.transfer
  simpa only [Array.length_toList,ByteArray.size] using copied

structure WireBytes (m : Arm64.Memory) (l : Layout) (i : Input) (a : Authdata) : Prop where
  descriptor : Descriptor m l.packet.base l.packet.bytes (resultBytes i a).size
  iv : Bytes m (l.packet.base + 24#64) i.iv.toList
  mask : Bytes m (l.packet.base + 40#64) (maskedHeader i a).data.toList
  encrypted : i.flag ≠ 1 →
    Bytes m (l.packet.base + 24#64 + BitVec.ofNat 64 (clear i a).size) (payload i a).data.toList

theorem WireBytes.encoded (fields : WireBytes m l i a) (sizes : Buffers l i a) :
    EncodedByteList m l.packet.base (wireList l i a) := by
  apply fields.descriptor.encode
  simp only [resultBytes,List.toList_toArray]
  apply Bytes.append
  · apply fields.iv.append
    rw [BitVec.add_assoc,Vector.length_toList]
    exact fields.mask
  · by_cases who : i.flag = 1
    · intro j h
      rw [Array.length_toList] at h
      have empty : (payload i a).data.size = 0 := sizes.noGcm who
      omega
    · rw [List.length_append,Vector.length_toList,Array.length_toList]
      have len : (clear i a).size = 16 + (maskedHeader i a).data.size := by
        rw [sizes.clearLen,← sizes.equalLen]
        rfl
      rw [← len]
      exact fields.encrypted who

theorem published (valid : l.Valid i) (ok : prepare i = .ok a)
    (admitted : i.flag = 2 → l.recordUsed i)
    (aad : EncodedByteList m l.output.base (aadList i a)) (wire : WireBytes m l i a) :
    l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧
      (aadList i a).WellFormed ∧ (wireList l i a).WellFormed ∧
      EncodedByteList m l.output.base (aadList i a) ∧
      EncodedByteList m l.packet.base (wireList l i a) := by
  have sizes := buffer_sizes valid ok
  refine ⟨?_,sizes.aad,sizes.wire,aad,wire.encoded sizes⟩
  unfold Layout.expected
  split
  · rename_i bad
    exact False.elim (Nat.not_lt.mpr (admitted bad.1).2 bad.2)
  · exact (native_reference ok).1

end Discv5.PacketEncode
