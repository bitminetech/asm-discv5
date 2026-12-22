import ImportedProofs.Secp256k1Sign.DatagramEmbedded
import ImportedProofs.Secp256k1Sign.DatagramIngress
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout SameField SameSlot tableSlot)
open OnMessagePacket (SlotAgreement memorySlot challengeSlot)
open OnHandshake (bytes Cache ChallengeView PeerKeys field member keyBuffers Searchable
  HandshakeData Ingress)
open AES128GHASH.RV64 (octets)
open Arm64 (Memory)

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
attribute [local irreducible] Memory.read8 Memory.read64

structure HandshakeState (l : Layout) (base : OnHandshake.Input) (m : Memory) : Prop where
  table : ∀ k < 32, SlotAgreement (memorySlot m (challengeSlot l k).base) (base.challenges k)
  slots : ∀ k < 256, SameSlot (tableSlot m (l.slot k).base) (base.sessions k)
  peers : PeerKeys l base m
  nodes : ∀ k < NodeFind.slotCount, m.read8 (member l k+104) = (base.table.slots k).findView.marker ∧
    SameField (field m (member l k)) (base.table.slots k).findView.identifier
  scalar : octets m l.state 32 = base.privateKey.toList
  challenge : ∀ j < 32, octets m (keyBuffers l j).challenge 63 = (base.challenge j).toList

variable {b : Buffers} {i : Input} {d : Delivery} {m : Memory} {id : NodeId}
  {sig key record : ByteArray} {l : Layout} {base : OnHandshake.Input} {out : SendMessage.Input}

theorem Delivered.handshakeId (h : Delivered b i d m)
    (hs : d.header.authdata = .handshake id sig key record) :
    Octets m (b.scratch+176) id.toList := by
  have auth := h.header.auth
  rw [hs,AuthBytes] at auth
  have src := auth.1
  rw [BitVec.add_assoc b.scratch 136 40] at src
  exact src

theorem Delivered.handshakeScan (h : Delivered b i d m)
    (hs : d.header.authdata = .handshake id sig key record) (work : l.scratch.base = b.scratch)
    (r : ReplyState l out m) (clock : out.now = base.now) (s : HandshakeState l base m) :
    ChallengeView l (receivedHandshake b i d id record m base) m := by
  refine ⟨r.state,r.clock.trans clock,?_,?_,s.table⟩
  · intro j hj
    rw [bytes,dif_pos hj,work]
    exact (h.handshakeId hs).vector ⟨j,hj⟩
  · intro j hj
    rw [bytes,dif_pos hj,work]
    simp only [receivedHandshake,handshakeInput,Vector.getElem_ofFn]
    exact h.sender ⟨j,hj⟩

theorem Delivered.handshakeData (h : Delivered b i d m) (valid : i.Valid)
    (hs : d.header.authdata = .handshake id sig key record) (work : l.scratch.base = b.scratch)
    (scan : ChallengeView l (receivedHandshake b i d id record m base) m)
    (recipient : octets m l.sourceId.base 32 = i.node.toList)
    (s : HandshakeState l base m) (j : Nat) (hj : j < 32) :
    HandshakeData l (receivedHandshake b i d id record m base) j 24 m := by
  refine ⟨⟨scan.state,scan.clock,scan.sender,scan.endpoint,s.slots⟩,
    h.embedded hs work base,h.cipher valid work base id record,?_,recipient,s.scalar,s.challenge j hj⟩
  change octets m (l.scratch.base+136) 1064 = (readHeader m (b.scratch+136)).toList
  rw [work,header_octets]

theorem Delivered.handshakeIngress (h : Delivered b i d m) (valid : i.Valid)
    (hs : d.header.authdata = .handshake id sig key record) (work : l.scratch.base = b.scratch)
    (origin : l.origin = .reply) (peer : out.peer = id) (dest : out.destination = i.sender.destination)
    (pad : out.padding = fun _ => 0) (localId : out.localId = i.node)
    (r : ReplyState l out m) (clock : out.now = base.now) (s : HandshakeState l base m) :
    Ingress l out (receivedHandshake b i d id record m base) 24 m := by
  have scan := h.handshakeScan hs work r clock s
  have recipient : octets m l.sourceId.base 32 = i.node.toList := by
    rw [← localId]
    apply List.ext_getElem
    · simp [octets]
    intro j _ hj
    simp only [octets,List.getElem_map,List.getElem_range,r.source j hj]
  refine ⟨scan,h.handshakeData valid hs work scan recipient s,s.peers,
    ⟨r.state,scan.sender,s.nodes⟩,h.outbound valid ?_ work origin dest pad r⟩
  rw [peer]
  exact h.handshakeId hs

end Discv5.OnDatagram
