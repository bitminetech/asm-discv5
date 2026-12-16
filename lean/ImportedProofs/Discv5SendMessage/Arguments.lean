import ImportedProofs.Discv5SendMessage.Octets

namespace Discv5.SendMessage
open Crypto.Baseline (Address)
open Arm64 (Memory)
open PacketEncode (Bytes Arguments)
open Crypto.HMACSHA256 (EncodedByteList)

variable {l : Layout} {i : Input} {m : Memory} {j : Nat}

structure ReadyHeader (m : Memory) (l : Layout) (i : Input) : Prop where
  flag : m.read64 (l.header.base+32) = 0
  iv : Bytes m l.iv.base (draw i i.start 16).toList
  src : Bytes m l.outgoingId.base i.localId.toList
  dst : Bytes m l.target.base i.peer.toList
  capacity : m.read64 l.output.base = 1304

structure ReadyBody (m : Memory) (l : Layout) (i : Input) : Prop where
  nonce : Bytes m l.nonce.base (material i).nonce.toList
  key : Bytes m (l.encoder (selected i) 0).key (material i).key.toList
  message : EncodedByteList m (l.encoder (selected i) 0).message.base
    ((l.encoder (selected i) 0).messageList (packet i (material i)))

theorem session_body (hit : selected i = some j)
    (nonce : Bytes m l.nonce.base (session i j).nonce.toList)
    (key : Bytes m (l.writeKey j).base (i.sessions j).writeKey.toList)
    (plain : EncodedByteList m l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩) :
    ReadyBody m l i := by
  constructor <;> unfold material <;> rw [hit]
  · exact nonce
  · exact key
  · exact plain

theorem probe_body (miss : selected i = none)
    (nonce : Bytes m l.nonce.base (draw i (i.start+1) 12).toList)
    (key : Bytes m l.probeKey.base (draw i (i.start+2) 16).toList)
    (words : ProbeWords m l)
    (body : Bytes m (l.probeData.base+24) (draw i (i.start+3) 4).toList) :
    ReadyBody m l i := by
  constructor <;> unfold material <;> rw [miss]
  · change Bytes m _ (probe i).nonce.toList
    rw [(probe_material i).1]
    exact nonce
  · change Bytes m _ (probe i).key.toList
    rw [(probe_material i).2.1]
    exact key
  · exact probe_list words body

theorem nonce_address (l : Layout) : l.header.base+16#64 = l.nonce.base := by
  unfold Layout.header Layout.nonce Layout.atOffset
  dsimp only
  rw [BitVec.add_assoc]
  rfl

theorem id_address (l : Layout) : l.header.base+40#64 = l.outgoingId.base := by
  unfold Layout.header Layout.outgoingId Layout.atOffset
  dsimp only
  rw [BitVec.add_assoc]
  rfl

/-- No assumption is made about the ignored handshake record or any
    other unused header bytes at the encoder call. -/
theorem encoder_arguments (hdr : ReadyHeader m l i) (body : ReadyBody m l i) (count : Word) :
    Arguments m (l.encoder (selected i) count) (packet i (material i)) := by
  have ordinary : (packet i (material i)).flag ≠ 1 := by simp [packet]
  have notRecord : (packet i (material i)).flag ≠ 2 := by simp [packet]
  refine ⟨⟨hdr.flag,hdr.iv,?_,fun _ => ?_,fun h => (ordinary h).elim,
    fun h => (ordinary h).elim,fun h => (notRecord h.1).elim,
    fun h => (notRecord h.1).elim,fun h => (notRecord h).elim,
    fun h => (notRecord h.1).elim,hdr.dst,body.key,body.message⟩,hdr.capacity⟩
  · change Bytes m (l.header.base + 16#64) _
    rw [nonce_address]
    exact body.nonce
  · change Bytes m (l.header.base + 40#64) _
    rw [id_address]
    exact hdr.src

end Discv5.SendMessage
