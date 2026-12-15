import Proofs.Discv5OnAddNodeWords
import Proofs.Discv5OnAddNodeProvenance

namespace Discv5.OnAddNode

open Discv5.ENRDecode (CheckedRecord littleEndian)
open Discv5.ENREndpoint (nativePort RecordFields)
open EthLib.Base.ByteOrder (ofBE)

def readFields (m : Octets) : RecordFields :=
  ⟨word64 m 120, word32 m 80, word64 m 88, word64 m 96, word64 m 104, word64 m 112⟩

variable {m : Octets} {r : CheckedRecord}

private theorem read_port {start : Nat} {p : Option UInt16}
    (s : Slice m start (littleEndian 8 ((p.map UInt16.toNat).getD 0))) :
    word64 m start = (p.map nativePort).getD 0 := by
  cases p with
  | none => exact le_word s (by decide)
  | some port =>
    apply le_word s
    change port.toNat < 2^64
    exact Nat.lt_trans port.toNat_lt (by decide)

theorem Published.sequence_word (h : Published m r) :
    word64 m 72 = BitVec.ofNat 64 r.record.seq.toNat :=
  le_word h.sequence r.record.seq.toNat_lt

theorem Published.fields_eq (h : Published m r) : readFields m = fields r := by
  have flags : r.presence < 2^64 := by
    unfold ENRDecode.CheckedRecord.presence
    cases r.ipv4.isSome <;> cases r.ipv6.isSome <;> cases r.udp4.isSome <;> cases r.udp6.isSome <;> decide
  unfold readFields
  rw [le_word h.flags flags, address4 h.ip4, read_port h.udp4, read_port h.udp6,
    show word64 m 96 = _ from address6 h.ip6 0 (by decide),
    show word64 m 104 = _ from address6 h.ip6 8 (by decide)]
  rfl

theorem Published.key_byte (h : Published m r) (size : r.publicKey.size = 33)
    (i : Nat) (hi : i < 33) : m (32+i) = r.publicKey.data[i]!.toBitVec :=
  h.key.atArray (by change i < r.publicKey.size; omega)

theorem Published.id_byte (h : Published m r) (i : Nat) (hi : i < 32) :
    m i = NodeAdd.idBytes (BitVec.ofNat 256 (NodeAdd.bigEndianNat r.nodeId.toArray.toList)) i := by
  have got := h.id i (by simpa using hi)
  rw [Nat.zero_add] at got
  rw [NodeAdd.idBytes, bigEndian_eq, word_byte _ (by simp) _ hi,
    getElem!_pos _ _ (by simpa using hi)]
  exact got

theorem Published.routing_layout {decompress : Decompress} {verify : Verify}
    (h : Published m r) (ok : Authentication decompress verify r) :
    NodeAdd.RoutingLayout r.record (readFields m) r.ipv4 r.ipv6 r.udp4 r.udp6 := by
  rw [h.fields_eq]
  exact routing ok

theorem Published.node_id (h : Published m r) {id : NodeAdd.NodeId}
    (lanes : ∀ i < 32, NodeAdd.idBytes id i = m i) :
    id = BitVec.ofNat 256 (NodeAdd.bigEndianNat r.nodeId.toArray.toList) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  let index := 31 - bit / 8
  have fit : index < 32 := by dsimp [index]; omega
  have offset : 8 * (31 - index) + bit % 8 = bit := by dsimp [index]; omega
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    ((lanes index fit).trans (h.id_byte index fit))
  simpa only [NodeAdd.idBytes, BitVec.getLsbD_extractLsb', Nat.mod_lt bit (by decide : 0 < 8),
    decide_true, Bool.true_and, offset] using eq

theorem Published.key_eq (h : Published m r) (size : r.publicKey.size = 33)
    {key : Vector UInt8 33} (lanes : ∀ i, (hi : i < 33) → key[i].toBitVec = m (32+i)) :
    key = ⟨r.publicKey.data, size⟩ := by
  apply Vector.ext
  intro i hi
  apply UInt8.eq_of_toBitVec_eq
  rw [lanes i hi, h.key_byte size i hi,
    getElem!_pos _ _ (by change i < r.publicKey.size; omega)]
  rfl

end Discv5.OnAddNode
