import ImportedProofs.Secp256k1Sign.DatagramEncrypted
import ImportedProofs.Discv5OnMessagePacket.Ingress

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5 (NodeId)
open SendMessage (Layout SameField SameSlot tableSlot Generator)
open OnMessagePacket (PeerTable SlotAgreement memorySlot challengeSlot nativeMint
  Pending Ingress MintSource ChallengeView extend)
open Arm64 (Memory)
open PacketEncode (Bytes)

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
attribute [local irreducible] Memory.read8 Memory.read64

/-- Incoming sender, address, decoded nonce, packet and plaintext capacity
    are supplied by the decoder and the caller's own stores. The remaining
    inputs reside in the state, queue or fixed scratch prefix. -/
structure ReplyState (l : Layout) (out : SendMessage.Input) (m : Memory) : Prop where
  state : m.read64 (l.scratch.base+8) = l.state
  clock : m.read64 (l.scratch.base+24) = out.now
  actions : m.read64 (l.scratch.base+16) = l.actions.base
  capacity : m.read64 l.actions.base = BitVec.ofNat 64 out.capacity
  used : m.read64 (l.actions.base+16) = BitVec.ofNat 64 out.used
  source : Bytes m l.sourceId.base out.localId.toList
  generator : Generator m l out out.start
  slots : ∀ k < 256, SameSlot (tableSlot m (l.slot k).base) (out.sessions k).slot
  counter : ∀ k < 256, m.read64 ((l.slot k).base+104) = (out.sessions k).counter
  key : ∀ k < 256, Bytes m (l.writeKey k).base (out.sessions k).writeKey.toList
  size : m.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes
  offset : m.read64 (l.actions.base+8) = 24

structure MessageState (l : Layout) (base : OnMessagePacket.Input) (m : Memory) : Prop where
  table : ∀ k < 32, SlotAgreement (memorySlot m (challengeSlot l k).base) (base.slots k)
  marker : ∀ k < 442, ((nativeMint l m).nodes k).marker = (base.nodes k).marker
  peer : ∀ k < 442, SameField ((nativeMint l m).nodes k).identifier (base.nodes k).identifier
  sequence : ∀ k < 442, (nativeMint l m).sequence k = base.sequence k
  seed : (nativeMint l m).randomKey = base.randomKey
  counter : (nativeMint l m).randomCounter = base.counter

variable {b : Buffers} {i : Input} {d : Delivery} {m : Memory} {id : NodeId}
  {l : Layout} {base : OnMessagePacket.Input} {out : SendMessage.Input}

theorem Delivered.outbound (h : Delivered b i d m) (valid : i.Valid)
    (sender : Octets m (b.scratch+176) out.peer.toList) (work : l.scratch.base = b.scratch)
    (origin : l.origin = .reply) (dest : out.destination = i.sender.destination)
    (pad : out.padding = fun _ => 0) (r : ReplyState l out m) : Reply.Before m l out := by
  refine ⟨?_,⟨r.actions,r.capacity,r.used,?_⟩,r.state,r.clock,?_,
    r.source,r.generator,r.slots,r.counter,r.key,r.size,r.offset⟩
  · rw [dest]
    exact i.sender.wellFormed
  · intro k
    rw [dest,pad,Endpoint.forwarded valid.1]
    simp only [Layout.endpoint,origin,Layout.atOffset,work]
    exact h.stored.sender k
  · simp only [Layout.target,origin,Layout.atOffset,work]
    exact sender

theorem Delivered.before (h : Delivered b i d m) (valid : i.Valid)
    (msg : d.header.authdata = .message id) (work : l.scratch.base = b.scratch)
    (origin : l.origin = .reply) (peer : PeerTable (messageInput i d id base) out)
    (r : ReplyState l out m) : Reply.Before m l out := by
  refine h.outbound valid ?_ work origin peer.udp peer.padding r
  rw [peer.id]
  exact h.idBytes msg

theorem Delivered.challenge (h : Delivered b i d m) (valid : i.Valid)
    (msg : d.header.authdata = .message id) (work : l.scratch.base = b.scratch)
    (r : ReplyState l out m) (clock : out.now = base.now) (s : MessageState l base m) :
    ChallengeView l (messageInput i d id base) base.slots m := by
  refine ⟨r.state,r.clock.trans clock,?_,?_,s.table⟩
  · intro k hk
    rw [extend,dif_pos hk,work]
    exact (h.idBytes msg).vector ⟨k,hk⟩
  · intro k hk
    rw [extend,dif_pos hk,work,(message_sender h.selected valid id base).2]
    exact h.sender ⟨k,hk⟩

theorem Delivered.mint (h : Delivered b i d m) (work : l.scratch.base = b.scratch)
    (id : NodeId) (s : MessageState l base m) :
    MintSource l (messageInput i d id base) m := by
  refine ⟨?_,s.marker,s.peer,s.sequence,s.seed,s.counter⟩
  apply Vector.ext
  intro k hk
  simp only [nativeMint,Vector.getElem_ofFn,work,h.nonce,messageInput,opening]
  rfl

theorem Delivered.ingress (h : Delivered b i d m) (valid : i.Valid)
    (msg : d.header.authdata = .message id) (work : l.scratch.base = b.scratch)
    (origin : l.origin = .reply) (peer : PeerTable (messageInput i d id base) out)
    (r : ReplyState l out m) (clock : out.now = base.now) (s : MessageState l base m)
    (pending : Pending l (messageInput i d id base) m) :
    Ingress l (messageInput i d id base) out m :=
  ⟨h.before valid msg work origin peer r,h.challenge valid msg work r clock s,
    pending,h.mint work id s⟩

end Discv5.OnDatagram
