import ImportedProofs.Secp256k1Sign.DatagramHeaderLink
import ImportedProofs.Secp256k1Sign.DatagramEncrypted
import ImportedProofs.Discv5OnHandshake.HandshakeData

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout)
open OnHandshake (EmbeddedAt CipherInput decodedHeader)
open OnAddNode.ARM64 (load64)
open AES128GHASH.RV64 (octets)
open Arm64 (Memory)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
attribute [local irreducible] Memory.read8 Memory.read64

variable {b : Buffers} {i : Input} {d : Delivery} {m : Memory} {id : NodeId}
  {sig key record : ByteArray} {l : Layout}

def receivedHandshake (b : Buffers) (i : Input) (d : Delivery) (id : NodeId)
    (record : ByteArray) (m : Memory) (base : OnHandshake.Input) : OnHandshake.Input :=
  handshakeInput i d id record (readHeader m (b.scratch+136)) base

theorem header_octets (m : Memory) (p : Word) :
    octets m p 1064 = (readHeader m p).toList := by
  apply List.ext_getElem
  · simp [octets]
  intro j _ _
  simp only [octets,List.getElem_map,List.getElem_range,readHeader,Vector.getElem_toList,
    Vector.getElem_ofFn,RecordBuild.Change.window]

theorem Delivered.embedded (h : Delivered b i d m)
    (hs : d.header.authdata = .handshake id sig key record) (work : l.scratch.base = b.scratch)
    (base : OnHandshake.Input) :
    EmbeddedAt l (receivedHandshake b i d id record m base) m := by
  have auth := h.header.auth
  rw [hs,AuthBytes] at auth
  have data := auth.2.2.2
  rw [BitVec.add_assoc b.scratch 136 200] at data
  have loc : (OnHandshake.embedded l).base = b.scratch+336 := by
    change l.scratch.base+336 = _
    rw [work]
  constructor
  · rw [loc]
    refine (load64 m (b.scratch+336) 0).symm.trans ?_
    rw [BitVec.add_zero (b.scratch+336)]
    exact data.1
  · rw [loc]
    exact (load64 m (b.scratch+336) 8).symm.trans data.2
  · rw [loc]
    exact (load64 m (b.scratch+336) 16).symm.trans data.3
  · intro j
    rw [loc]
    have hj : j.val < record.size := j.isLt
    have read := data.bytes j
    change m.read8 (_ + BitVec.ofNat 64 (24+j.val)) = record[j.val]!.toBitVec at read
    rw [getElem!_pos record j.val hj] at read
    exact read

theorem Delivered.cipher (h : Delivered b i d m) (valid : i.Valid)
    (work : l.scratch.base = b.scratch) (base : OnHandshake.Input)
    (id : NodeId) (record : ByteArray) :
    CipherInput l (receivedHandshake b i d id record m base) 24 m := by
  refine ⟨valid.wellFormed,?_,?_,?_,?_⟩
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
