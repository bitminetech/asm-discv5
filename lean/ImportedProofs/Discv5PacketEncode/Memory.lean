import ImportedProofs.Discv5PacketEncode.Buffers
import Proofs.HMACSHA256.EncodedByteList

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

/-- All three native AES contracts use this byte view. The caller supplies
    memory grants independently of the words and payload read here. -/
def Bytes (m : Arm64.Memory) (base : Address) (xs : List UInt8) : Prop :=
  ∀ j (inside : j < xs.length), m.read8 (base + BitVec.ofNat 64 j) = xs[j].toBitVec

namespace Bytes

variable {m n : Arm64.Memory} {b c : Address} {xs ys : List UInt8}

theorem append (x : Bytes m b xs) (y : Bytes m (b + BitVec.ofNat 64 xs.length) ys) :
    Bytes m b (xs ++ ys) := by
  intro j bound
  by_cases first : j < xs.length
  · rw [List.getElem_append_left first]
    exact x j first
  · have le : xs.length ≤ j := by omega
    rw [List.getElem_append_right le]
    have fit : j - xs.length < ys.length := by rw [List.length_append] at bound; omega
    have h := y (j-xs.length) fit
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le le] at h
    exact h

theorem split (both : Bytes m b (xs ++ ys)) :
    Bytes m b xs ∧ Bytes m (b + BitVec.ofNat 64 xs.length) ys := by
  constructor
  · intro j h
    have value := both j (by rw [List.length_append];omega)
    rwa [List.getElem_append_left h] at value
  · intro j h
    have value := both (xs.length+j) (by rw [List.length_append];omega)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    simpa only [List.getElem_append_right (Nat.le_add_right xs.length j), Nat.add_sub_cancel_left]
      using value

theorem transfer (source : Bytes m b xs)
    (copy : ∀ j, j < xs.length → n.read8 (c + BitVec.ofNat 64 j) = m.read8 (b + BitVec.ofNat 64 j)) :
    Bytes n c xs := fun j h => (copy j h).trans (source j h)

theorem of_list {v : ByteList} (e : EncodedByteList m b v) :
    Bytes m (b + BitVec.ofNat 64 v.offset) v.bytes.data.toList := by
  intro j bound
  have hj : j < v.bytes.size := by simpa only [Array.length_toList,ByteArray.size] using bound
  have value := e.bytes ⟨j,hj⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Array.getElem_toList]
  simpa only [getElem!_pos v.bytes j hj] using value

theorem encode {v : ByteList}
    (content : Bytes m (b + BitVec.ofNat 64 v.offset) v.bytes.data.toList)
    (size : m.read64 b = BitVec.ofNat 64 v.size)
    (offset : m.read64 (b + 8#64) = BitVec.ofNat 64 v.offset)
    (count : m.read64 (b + 16#64) = BitVec.ofNat 64 v.bytes.size) :
    EncodedByteList m b v := by
  refine ⟨size,offset,count,?_⟩
  intro j
  have hj := j.isLt
  have byte := content j.val (by simpa only [Array.length_toList,ByteArray.size] using hj)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Array.getElem_toList] at byte
  rw [getElem!_pos v.bytes j.val hj]
  exact byte

end Bytes

structure InputBytes (m : Arm64.Memory) (l : Layout) (i : Input) : Prop where
  flag : m.read64 (l.head + 32#64) = i.flag.toBitVec
  iv : Bytes m l.head i.iv.toList
  nonce : Bytes m (l.head + 16#64) i.nonce.toList
  source : i.flag = 0 ∨ i.flag = 2 → Bytes m (l.head + 40#64) i.source.toList
  identityNonce : i.flag = 1 → Bytes m (l.head + 72#64) i.identityNonce.toList
  sequence : i.flag = 1 → m.read64 (l.head + 88#64) = i.sequence.toBitVec
  signature : l.recordUsed i → Bytes m (l.head + 96#64) i.signature.toList
  ephemeralKey : l.recordUsed i → Bytes m (l.head + 160#64) i.ephemeralKey.toList
  recordCount : i.flag = 2 → m.read64 (l.head + 216#64) = l.recordCount
  record : l.recordUsed i → EncodedByteList m l.record.base (l.recordList i)
  destination : Bytes m l.dest i.destination.toList
  key : Bytes m l.key i.key.toList
  message : EncodedByteList m l.message.base (l.messageList i)

structure Arguments (m : Arm64.Memory) (l : Layout) (i : Input) : Prop extends InputBytes m l i where
  capacity : m.read64 l.packet.base = BitVec.ofNat 64 l.packet.bytes

variable {m : Arm64.Memory} {l : Layout} {i : Input}

theorem InputBytes.record_words (data : InputBytes m l i) (use : l.recordUsed i) :
    m.read64 (l.head + 208#64) = BitVec.ofNat 64 l.recordOffset ∧
    m.read64 (l.head + 216#64) = l.recordCount ∧
    Bytes m l.recordData i.record.data.toList := by
  have h := data.record use
  refine ⟨?_,data.recordCount use.1,Bytes.of_list h⟩
  have off := h.offset
  change m.read64 (l.head + 200#64 + 8#64) = BitVec.ofNat 64 l.recordOffset at off
  rw [BitVec.add_assoc] at off
  exact off

theorem Arguments.preflight (data : Arguments m l i) :
    nativeCheck (m.read64 (l.head + 32#64)) (m.read64 (l.head + 216#64))
      (m.read64 (l.message.base + 16#64)) (m.read64 l.packet.base) = l.statusChoice i := by
  rw [data.flag,data.capacity,data.message.count]
  by_cases handshake : i.flag = 2
  · rw [data.recordCount handshake]
    rfl
  · have ne : i.flag.toBitVec ≠ 2#64 := fun eq => handshake (UInt64.toBitVec_inj.mp eq)
    simp only [Layout.statusChoice,nativeCheck,ne,false_and,if_false,Layout.messageList]

end Discv5.PacketEncode
