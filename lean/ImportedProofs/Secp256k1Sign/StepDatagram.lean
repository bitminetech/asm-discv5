import ImportedProofs.Secp256k1Sign.StepBuffer

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

open EthLibPacket.Networking.Discv5 (NodeId)
variable {node : NodeId}

theorem endpoint_byte (b : Stream) (p : Nat) (k : Fin 32) :
    (endpoint b p).byte k = b (p+16+k.val) := by
  unfold OnDatagram.Endpoint.byte endpoint
  dsimp only
  split
  · exact word_byte b _ _ (by omega)
  split
  · rw [word_byte _ _ _ (by omega)]
    congr 1
    omega
  simp only [bytes,Vector.getElem_ofFn,UInt8.toBitVec_ofBitVec]
  congr 1
  omega

theorem packet_size (b : Stream) (p : Nat) (node : NodeId) :
    (datagram b p node).packet.size = (word b (p+48)).toNat := by
  simp [datagram,ByteArray.size]

theorem packet_at (b : Stream) (p : Nat) (node : NodeId) (j : Nat)
    (bound : j < (datagram b p node).packet.size) :
    (datagram b p node).packet[j].toBitVec = b (p+56+j) := by
  have hi : j < (word b (p+48)).toNat := by rwa [packet_size] at bound
  change ((bytes b (p+56) (word b (p+48)).toNat)[j]'hi).toBitVec = _
  simp [bytes]

theorem datagram_data {buf : OnDatagram.Buffers} (h : EventBytes m buf.event b p n)
    (valid : body b p n 1 = true)
    (id : ∀ k : Fin 32, window m (buf.state+72) k.val = node[k].toBitVec) :
    (datagram b p node).Valid ∧ OnDatagram.Encoded buf (datagram b p node) m := by
  obtain ⟨ok,bound⟩ := valid_datagram valid node
  refine ⟨ok,?_,?_,?_,id⟩
  · intro k
    exact (h.slice 16 k.val (by omega)).trans (endpoint_byte b p k).symm
  · intro j hj
    rw [packet_size,BitVec.ofNat_toNat]
    exact h.little 48 (by omega) j hj
  · intro j hj
    rw [packet_at]
    exact h.slice 56 j (by omega)

end Discv5.Step
