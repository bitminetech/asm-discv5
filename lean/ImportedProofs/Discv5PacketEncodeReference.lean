import EthLibPacket.Networking.Discv5.Packet
import Init.Data.ByteArray.Lemmas

namespace Discv5.PacketEncode

open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography

/-- The contents of the ABI arguments after decoding their individual fields.
The record and message are the bytes selected by their ByteList offsets and counts. -/
structure Input where
  iv : Vector UInt8 16
  nonce : Vector UInt8 12
  flag : UInt64
  source : NodeId
  identityNonce : Vector UInt8 16
  sequence : UInt64
  signature : Vector UInt8 64
  ephemeralKey : Vector UInt8 33
  record : ByteArray
  destination : NodeId
  key : Aes.Key .aes128
  message : ByteArray
  capacity : Nat

inductive Error where
  | invalidPacket
  | bufferTooSmall
  | protocol (error : PacketError)
  | encryption (error : Aes.Gcm.Error)

/-- The documented authdata variants use the fixed v4 signature and key sizes. -/
def authdata (i : Input) : Except Error Authdata :=
  if i.flag = 0 then .ok (.message i.source)
  else if i.flag = 1 then .ok (.whoareyou i.identityNonce i.sequence)
  else if i.flag = 2 ∧ i.record.size ≤ 300 then
    .ok (.handshake i.source ⟨i.signature.toArray⟩ ⟨i.ephemeralKey.toArray⟩ i.record)
  else .error .invalidPacket

def authLength : Authdata → Nat
  | .message _ => 32
  | .whoareyou _ _ => 24
  | .handshake _ _ _ record => 131 + record.size

def sealedLength (i : Input) : Authdata → Nat
  | .whoareyou .. => 0
  | _ => i.message.size + 16

def totalLength (i : Input) (auth : Authdata) : Nat :=
  39 + authLength auth + sealedLength i auth

/-- The ABI rejects an oversize packet before checking the output ByteList's room. -/
def prepare (i : Input) : Except Error Authdata := do
  let auth ← authdata i
  let length := totalLength i auth
  if 1280 < length then throw .invalidPacket
  if i.capacity < 24 + length then throw .bufferTooSmall
  return auth

structure Output where
  clear : ByteArray
  wire : ByteArray

/-- Delegates framing and masking to the pinned Packet reference. For flags 0
and 2 the same reference seals the plaintext. WHOAREYOU has no sealed suffix. -/
def reference (i : Input) : Except Error Output := do
  let auth ← prepare i
  let packet : Packet := ⟨i.iv, ⟨i.nonce, auth⟩, .empty⟩
  let clear ← packet.messageAd.mapError .protocol
  let wire ← match auth with
    | .whoareyou .. => (packet.encode i.destination).mapError .protocol
    | _ => sealPacket .protocol .encryption i.key i.destination i.iv packet.header i.message
  return ⟨clear, wire⟩

/-- The authdata bytes written by the encoder before AES. -/
def authBytes (i : Input) : Authdata → List UInt8
  | .message _ => i.source.toList
  | .whoareyou .. =>
    i.identityNonce.toList ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList
  | .handshake .. =>
    i.source.toList ++ [64, 33] ++ i.signature.toList ++
      i.ephemeralKey.toList ++ i.record.data.toList

/-- Header bytes after the masking IV, with the flags and size fields expanded
as the native stores write them. -/
def headerBytes (i : Input) (auth : Authdata) : List UInt8 :=
  [100, 105, 115, 99, 118, 53, 0, 1, UInt8.ofNat i.flag.toNat] ++
    i.nonce.toList ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength auth)).toList ++
    authBytes i auth

theorem auth_agrees {i : Input} {auth : Authdata} (checked : authdata i = .ok auth) :
    auth.encode = authBytes i auth ∧ auth.encode.length = authLength auth ∧
    auth.fits = true ∧ auth.flag = UInt8.ofNat i.flag.toNat ∧ authLength auth ≤ 431 := by
  unfold authdata at checked
  split at checked
  · rename_i flag
    cases checked
    simp [Authdata.encode, authBytes, authLength, Authdata.fits, Authdata.flag, flag]
  · split at checked
    · rename_i flag
      cases checked
      simp [Authdata.encode, authBytes, authLength, Authdata.fits, Authdata.flag, flag]
    · split at checked
      · rename_i valid
        obtain ⟨flag, bound⟩ := valid
        cases checked
        have signatureSize : (⟨i.signature.toArray⟩ : ByteArray).size = 64 :=
          i.signature.size_toArray
        have ephemeralKeySize : (⟨i.ephemeralKey.toArray⟩ : ByteArray).size = 33 :=
          i.ephemeralKey.size_toArray
        have signatureBytes : i.signature.toArray.toList = i.signature.toList := rfl
        have ephemeralKeyBytes : i.ephemeralKey.toArray.toList = i.ephemeralKey.toList := rfl
        simp [Authdata.encode, authBytes, authLength, Authdata.fits, Authdata.flag, flag,
          signatureSize, ephemeralKeySize, signatureBytes, ephemeralKeyBytes]
        omega
      · contradiction

theorem header_agrees {i : Input} {auth : Authdata} (checked : authdata i = .ok auth) :
    (⟨i.nonce, auth⟩ : Header).encode = .ok (headerBytes i auth) := by
  obtain ⟨bytes, length, fits, flag, bound⟩ := auth_agrees checked
  have small : authLength auth < 2 ^ 16 := by omega
  unfold Header.encode headerBytes
  dsimp only
  rw [length]
  simp [PROTOCOL_ID, VERSION, fits, flag, small, bytes]

theorem clear_agrees {i : Input} {auth : Authdata} (checked : authdata i = .ok auth) :
    (⟨i.iv, ⟨i.nonce, auth⟩, .empty⟩ : Packet).messageAd =
      .ok ⟨(i.iv.toList ++ headerBytes i auth).toArray⟩ := by
  unfold Packet.messageAd
  simp only [header_agrees checked]
  rfl

end Discv5.PacketEncode
