import ImportedProofs.Discv5PacketEncode.Publication
import Reference.Discv5StoreBE

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address)

variable {i : Input} {a : Authdata} {m : Arm64.Memory} {l : Layout}

/-- StoreBE is checked against the base provider. The packet provider
    exposes the same bytes through its isolated, pinned module tree. -/
theorem sequence_bytes (i : Input) :
    StoreBE.ethlibEncode i.sequence.toBitVec 8 =
    (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList.map UInt8.toBitVec := by
  rfl

def sequenceAt (m : Arm64.Memory) (l : Layout) (i : Input) : Prop :=
  ∀ j : Fin 8, m.read8 (l.head + 607#64 + BitVec.ofNat 64 j.val) =
    (StoreBE.ethlibEncode i.sequence.toBitVec 8)[j.val]'(by simp [j.isLt])

theorem sequence_content (sequence : sequenceAt m l i) :
    Bytes m (l.head + 607#64) (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList := by
  intro j hj
  have fit : j < 8 := by simpa using hj
  have data := sequence ⟨j,fit⟩
  simp only [sequence_bytes,List.getElem_map] at data
  exact data

/-- Three native alternatives converge at publication of the clear header. -/
def AuthFields (m : Arm64.Memory) (l : Layout) (i : Input) : Authdata → Prop
  | .message .. => Bytes m (l.head + 591#64) i.source.toList
  | .whoareyou .. => Bytes m (l.head + 591#64) i.identityNonce.toList ∧ sequenceAt m l i
  | .handshake .. =>
    Bytes m (l.head + 591#64) i.source.toList ∧
    Bytes m (l.head + 623#64) [64,33] ∧
    Bytes m (l.head + 625#64) i.signature.toList ∧
    Bytes m (l.head + 689#64) i.ephemeralKey.toList ∧
    Bytes m (l.head + 722#64) i.record.data.toList

theorem AuthFields.content (fields : AuthFields m l i a) :
    Bytes m (l.head + 591#64) (authBytes i a) := by
  cases a with
  | message => exact fields
  | whoareyou =>
    obtain ⟨nonce,seq⟩ := fields
    apply nonce.append
    rw [BitVec.add_assoc,Vector.length_toList]
    exact sequence_content seq
  | handshake =>
    obtain ⟨sender,widths,sig,key,record⟩ := fields
    unfold authBytes
    refine (((sender.append ?_).append ?_).append ?_).append ?_
    · rw [BitVec.add_assoc,Vector.length_toList]
      exact widths
    · simp only [BitVec.add_assoc,List.length_append,Vector.length_toList]
      exact sig
    · simp only [BitVec.add_assoc,List.length_append,Vector.length_toList]
      exact key
    · simp only [BitVec.add_assoc,List.length_append,Vector.length_toList]
      exact record

theorem width_content {h : Nat} (ok : prepare i = .ok a) (size : h = (clear i a).size)
    (high : m.read8 (l.head+589#64) = ((BitVec.ofNat 64 h - 39#64) >>> 8).truncate 8)
    (low : m.read8 (l.head+590#64) = (BitVec.ofNat 64 h - 39#64).truncate 8) :
    Bytes m (l.head+589#64) (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList := by
  have checked := (prepared ok).1
  have room := (prepared ok).2.1
  unfold totalLength at room
  rw [clear_length checked] at size
  have len : (BitVec.ofNat 64 h - 39#64).toNat = authLength a := by
    have fits : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le (by change 39 ≤ (BitVec.ofNat 64 h).toNat; omega)]
    change (BitVec.ofNat 64 h).toNat - 39 = _
    omega
  intro j hj
  rw [Vector.length_toList] at hj
  have index : j = 0 ∨ j = 1 := by omega
  rcases index with rfl | rfl
  · rw [BitVec.add_assoc]
    change m.read8 (l.head+589#64) = (UInt8.ofNat (authLength a / 256)).toBitVec
    rw [high]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,len]
    rfl
  · rw [BitVec.add_assoc]
    change m.read8 (l.head+590#64) = (UInt8.ofNat (authLength a)).toBitVec
    rw [low]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate,BitVec.toNat_setWidth,len]
    rfl

theorem clear_fields {h : Nat} (ok : prepare i = .ok a) (size : h = (clear i a).size)
    (descriptor : Descriptor m l.output.base 536 h)
    (iv : Bytes m (l.head + 552#64) i.iv.toList)
    (protocol : Bytes m (l.head + 568#64) [100,105,115,99,118,53])
    (version : Bytes m (l.head + 574#64) [0,1,UInt8.ofNat i.flag.toNat])
    (nonce : Bytes m (l.head + 577#64) i.nonce.toList)
    (high : m.read8 (l.head+589#64) = ((BitVec.ofNat 64 h - 39#64) >>> 8).truncate 8)
    (low : m.read8 (l.head+590#64) = (BitVec.ofNat 64 h - 39#64).truncate 8)
    (fields : AuthFields m l i a) : ClearBytes m l i a := by
  refine ⟨size ▸ descriptor,iv,?_,nonce,width_content ok size high low,fields.content⟩
  apply protocol.append (ys := [0,1,UInt8.ofNat i.flag.toNat])
  rw [BitVec.add_assoc]
  exact version

end Discv5.PacketEncode
