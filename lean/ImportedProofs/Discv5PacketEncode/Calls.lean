import ImportedProofs.Discv5PacketEncode.Seal

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE toBE ofBE_lt ofBE_toBE_of_lt)

variable {i : Input} {a : Authdata}

def plainHeader (i : Input) (a : Authdata) : ByteArray := ⟨(headerBytes i a).toArray⟩

def maskedHeader (i : Input) (a : Authdata) : ByteArray :=
  aes128CtrXor (aes128Expand (maskingKey i.destination)) i.iv (plainHeader i a) .full

def payload (i : Input) (a : Authdata) : ByteArray :=
  match a with
  | .whoareyou .. => .empty
  | _ => gcmSeal i.key i.nonce i.message (clear i a)

def resultBytes (i : Input) (a : Authdata) : ByteArray :=
  ⟨(i.iv.toList ++ (maskedHeader i a).data.toList ++ (payload i a).data.toList).toArray⟩

theorem mask_call (ok : prepare i = .ok a) :
    aes128Ctr (maskingKey i.destination) i.iv ⟨520,24,plainHeader i a⟩ 520 =
      (0,some ⟨520,24,maskedHeader i a⟩) := by
  have room : aes128CtrRequired ⟨520,24,plainHeader i a⟩ ≤ 520 := by
    change 24 + (headerBytes i a).toArray.size ≤ 520
    rw [List.size_toArray]
    exact (staging ok).1
  rw [aes128Ctr,if_neg (Nat.not_lt.mpr room)]
  rfl

theorem payload_size (i : Input) (a : Authdata) :
    (payload i a).size = sealedLength i a := by
  cases a with
  | whoareyou => rfl
  | message | handshake => exact gcmSeal_size _ _ _ _

theorem payload_sealed (ok : prepare i = .ok a) : Sealed i a (payload i a) := by
  obtain ⟨checked,limit,_⟩ := prepared ok
  have bound := (auth_agrees checked).2.2.2.2
  have header : (clear i a).size ≤ 470 := by rw [clear_length checked]; omega
  unfold totalLength at limit
  cases a with
  | whoareyou => rfl
  | message | handshake =>
    simp only [sealedLength] at limit
    exact sealed_agrees i.key i.nonce i.message _ (by omega) header

theorem seal_call (ok : prepare i = .ok a) (used : i.flag ≠ 1)
    (size offset : Nat) :
    gcmAE i.key i.nonce ⟨size,offset,i.message⟩ ⟨536,24,clear i a⟩ 1304 =
      (0,some ⟨1304,24,payload i a⟩) := by
  have checked := (prepared ok).1
  have enough := (staging ok).2.2.1
  unfold authdata at checked
  split at checked
  · cases checked
    exact (gcmAE_accept _ _ _ _ _ (by
      change 24 + i.message.size + 16 ≤ 1304
      simp only [sealedLength] at enough
      omega)).1
  · split at checked
    · cases checked
      exact (gcmAE_accept _ _ _ _ _ (by
        change 24 + i.message.size + 16 ≤ 1304
        simp only [sealedLength] at enough
        omega)).1
    · contradiction

theorem result_wire (i : Input) (a : Authdata) : resultBytes i a = wire i a (payload i a) := by
  rw [resultBytes,wire,masked]
  rfl

/-- Exact bytes produced by the two native cipher references. For WHOAREYOU
    the suffix is empty and no authenticated-encryption call is needed. -/
theorem native_reference (ok : prepare i = .ok a) :
    reference i = .ok ⟨clear i a,resultBytes i a⟩ ∧
    (resultBytes i a).size = totalLength i a ∧
    (maskedHeader i a).size = 23 + authLength a := by
  have checked := (prepared ok).1
  rw [result_wire]
  refine ⟨assembled ok (payload_sealed ok) (payload_size _ _),
    wire_length checked _ (payload_size _ _),?_⟩
  rw [maskedHeader,aes128CtrXor_size]
  change (headerBytes i a).toArray.size = _
  rw [List.size_toArray,header_length checked]

end Discv5.PacketEncode
