import EthLibPacket.Networking.Discv5.Packet
import Reference.AES128CTR
import Init.Data.ByteArray.Lemmas

namespace Discv5.PacketDecode

open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)
open Crypto.Reference (aes128CtrXor aes128Expand)

/-- The ABI returns the received header bytes, including the wire version. -/
structure Header where
  maskingIv : Block
  nonce : Vector UInt8 12
  authdata : Authdata
  associated : List UInt8

def masked (packet : ByteArray) : List UInt8 :=
  (packet.data.toList.drop 16).take 496

def authSize (plain : List UInt8) : Nat :=
  EthLibPacket.Base.ByteOrder.ofBE ((plain.drop 21).take 2)

/-- Apply the discv5 v4 packet envelope rules to the pinned authdata codec. The
header-only ABI keeps version numbers above one and permits a sealed suffix on
WHOAREYOU packets. Both distinctions apply before message interpretation. -/
def decodeClear (packetSize : Nat) (iv : Block) (plain : List UInt8) : Option Header := do
  if plain.take 6 ≠ PROTOCOL_ID then none else
  if (plain.drop 6).take 2 = [0, 0] then none else
  let flag ← plain[8]?
  let nonce ← Authdata.vectorOf 12 ((plain.drop 9).take 12)
  let n := authSize plain
  if (flag ≠ 1 ∧ packetSize < 87) ∨ packetSize < 39 + n ∨ 473 < n then none else
  let authdata ← (Authdata.decode flag ((plain.drop 23).take n)).toOption
  match authdata with
  | .handshake _ signature ephemeralKey record =>
    if signature.size ≠ 64 ∨ ephemeralKey.size ≠ 33 ∨ 300 < record.size then none else
    some ⟨iv, nonce, authdata, iv.toList ++ plain.take (23 + n)⟩
  | _ => some ⟨iv, nonce, authdata, iv.toList ++ plain.take (23 + n)⟩

def reference (localId : NodeId) (packet : ByteArray) : Option Header := do
  if packet.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.size then none else
  let iv ← Authdata.vectorOf 16 (packet.data.toList.take 16)
  decodeClear packet.size iv (mask localId iv (masked packet))

def unmasked (localId : NodeId) (iv : Block) (data : ByteArray) : ByteArray :=
  aes128CtrXor (aes128Expand (maskingKey localId)) iv data .full

theorem unmasked_agrees (localId : NodeId) (iv : Block) (bytes : List UInt8) :
    mask localId iv bytes = (unmasked localId iv ⟨bytes.toArray⟩).data.toList := by
  have sameCounter (m : Nat) (block : Block) :
      EthLibPacket.Cryptography.Aes.inc m block = EthLib.Cryptography.Aes.inc m block := by
    unfold EthLibPacket.Cryptography.Aes.inc EthLib.Cryptography.Aes.inc
      EthLibPacket.Cryptography.Aes.blockToNat EthLib.Cryptography.Aes.blockToNat
    rw [EthLibPacket.Base.ByteOrder.ofBE_eq_foldl, EthLib.Base.ByteOrder.ofBE_eq_foldl]
    rfl
  have sameMode (cipher : Block → Block) (m blocks : Nat) (counter : Block)
      (data : List UInt8) (out : Array UInt8) :
      EthLibPacket.Cryptography.Aes.xorKeystream.go cipher m blocks counter data out =
        EthLib.Cryptography.Aes.xorKeystream.go cipher m blocks counter data out := by
    induction blocks generalizing counter data out with
    | zero => rfl
    | succ remaining ih =>
      rw [EthLibPacket.Cryptography.Aes.xorKeystream.go, EthLib.Cryptography.Aes.xorKeystream.go, sameCounter]
      exact ih _ _ _
  unfold mask unmasked aes128CtrXor
  simp only [EthLibPacket.Cryptography.Aes.ctr, EthLib.Cryptography.Aes.ctr,
    EthLibPacket.Cryptography.Aes.xorKeystream, EthLib.Cryptography.Aes.xorKeystream]
  rw [sameMode]
  rfl

theorem masked_length (packet : ByteArray) :
    (masked packet).length = min 496 (packet.size - 16) := by
  unfold masked
  rw [List.length_take, List.length_drop, Array.length_toList]
  rfl

theorem unmasked_length (localId : NodeId) (iv : Block) (data : ByteArray) :
    (unmasked localId iv data).size = data.size :=
  Crypto.Reference.aes128CtrXor_size _ _ _ _

end Discv5.PacketDecode
