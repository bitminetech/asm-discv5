import ImportedProofs.Secp256k1Sign.DatagramMessageLink
import ImportedProofs.Secp256k1Sign.DatagramDelivery
import ImportedProofs.Discv5OnMessagePacket.Buffers

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout)
open OnMessagePacket (keyArea Encrypted)
open Arm64 (Memory)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
attribute [local irreducible] Memory.read8 Memory.read64

variable {b : Buffers} {i : Input} {d : Delivery} {m : Memory} {id : NodeId}
  {l : Layout} {base : OnMessagePacket.Input}

theorem Octets.vector {n : Nat} {v : Vector UInt8 n} {p : Word}
    (bytes : Octets m p v.toList) (j : Fin n) :
    m.read8 (p + BitVec.ofNat 64 j.val) = v[j].toBitVec := by
  have h := bytes j.val (by simp)
  simpa using h

theorem Delivered.idBytes (h : Delivered b i d m) (msg : d.header.authdata = .message id) :
    Octets m (b.scratch+176) id.toList := by
  have auth := h.header.auth
  rw [msg,AuthBytes,BitVec.add_assoc] at auth
  exact auth

theorem Delivered.nonce (h : Delivered b i d m) (j : Fin 12) :
    m.read8 (b.scratch + 152 + BitVec.ofNat 64 j.val) = d.header.nonce[j].toBitVec := by
  have bytes := h.header.nonce.vector j
  rw [BitVec.add_assoc b.scratch 136 16] at bytes
  exact bytes

/-- Only the session read keys come from node storage. The datagram copy,
    decode and reset provide every other input to the decryption boundary. -/
theorem Delivered.encrypted (h : Delivered b i d m) (valid : i.Valid)
    (work : l.scratch.base = b.scratch) (id : NodeId)
    (keys : ∀ k < 256, ∀ j : Fin 16, m.read8 ((keyArea l k).base + BitVec.ofNat 64 j.val) =
      (base.readKey k)[j].toBitVec) :
    Encrypted l (messageInput i d id base) 24 m := by
  refine ⟨valid.wellFormed,?_,?_,?_,keys,?_⟩
  · change Crypto.HMACSHA256.EncodedByteList m (l.scratch.base+8080) i.inbound
    rw [work]
    exact h.stored.packet
  · change Crypto.HMACSHA256.EncodedByteList m (l.scratch.base+136+528)
      ⟨536,24,(opening d.header).associated⟩
    rw [work]
    exact h.header.associated
  · intro j
    change m.read8 (l.scratch.base+136+16+BitVec.ofNat 64 j.val) = d.header.nonce[j].toBitVec
    rw [work]
    exact h.header.nonce.vector j
  · change m.read64 (l.scratch.base+5472) = 1304
    rw [work]
    exact h.empty.1

end Discv5.OnDatagram
