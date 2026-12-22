import EthLibPacket.Networking.Discv5.Packet
import Reference.AES128CTR
import Reference.Discv5SendPacket

namespace Discv5.SendWhoareyou

open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)
open Crypto.Reference (aes128CtrXor aes128Expand aes128CtrXor_size)

structure Challenge where
  peer : NodeId
  destination : Discv5.SendPacket.Destination
  padding : Fin 32 → UInt8
  iv : Block
  nonce : Vector UInt8 12
  idNonce : Vector UInt8 16
  enrSequence : UInt64

def Challenge.packet (challenge : Challenge) : Packet :=
  ⟨challenge.iv, ⟨challenge.nonce, .whoareyou challenge.idNonce challenge.enrSequence⟩,
    ByteArray.empty⟩

def Challenge.headerBytes (challenge : Challenge) : List UInt8 :=
  PROTOCOL_ID ++ VERSION ++ [1] ++ challenge.nonce.toList ++ [0, 24] ++
    challenge.idNonce.toList ++ (EthLibPacket.Base.ByteOrder.toBE 8 challenge.enrSequence.toNat).toList

/-- The assembly keeps an unmasked packet in the slot and gives its header
to the CTR entry in a separate ByteList. -/
def Challenge.slotData (challenge : Challenge) : List UInt8 :=
  challenge.iv.toList ++ challenge.headerBytes

def Challenge.maskedHeader (challenge : Challenge) : ByteArray :=
  aes128CtrXor (aes128Expand (maskingKey challenge.peer)) challenge.iv
    ⟨challenge.headerBytes.toArray⟩ .full

def Challenge.wireBytes (challenge : Challenge) : ByteArray :=
  ⟨(challenge.iv.toList ++ challenge.maskedHeader.data.toList).toArray⟩

theorem header_size (challenge : Challenge) : challenge.headerBytes.length = 47 := by
  simp [Challenge.headerBytes, PROTOCOL_ID, VERSION]

theorem slot_size (challenge : Challenge) : challenge.slotData.length = 63 := by
  simp [Challenge.slotData, header_size]

theorem wire_size (challenge : Challenge) : challenge.wireBytes.size = 63 := by
  change (challenge.iv.toList ++ challenge.maskedHeader.data.toList).toArray.size = 63
  rw [List.size_toArray, List.length_append, Vector.length_toList, Array.length_toList]
  change 16 + challenge.maskedHeader.size = 63
  rw [Challenge.maskedHeader, aes128CtrXor_size]
  change 16 + challenge.headerBytes.toArray.size = 63
  rw [List.size_toArray, header_size]

theorem header_agrees (challenge : Challenge) :
    challenge.packet.header.encode = .ok challenge.headerBytes := by
  have sizeBytes : (EthLibPacket.Base.ByteOrder.toBE 2 24).toList = [0, 24] := by decide
  simp [Challenge.packet, Challenge.headerBytes, Header.encode, Authdata.encode, Authdata.fits,
    Authdata.flag, sizeBytes]

theorem mask_agrees (challenge : Challenge) :
    mask challenge.peer challenge.iv challenge.headerBytes = challenge.maskedHeader.data.toList := by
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
  unfold EthLibPacket.Networking.Discv5.mask Challenge.maskedHeader aes128CtrXor
  simp only [EthLibPacket.Cryptography.Aes.ctr, EthLib.Cryptography.Aes.ctr,
    EthLibPacket.Cryptography.Aes.xorKeystream, EthLib.Cryptography.Aes.xorKeystream]
  rw [sameMode]
  rfl

theorem wire_agrees (challenge : Challenge) :
    challenge.packet.encode challenge.peer = .ok challenge.wireBytes := by
  have enough : challenge.wireBytes.size ≤ MAX_PACKET_SIZE := by
    rw [wire_size]
    decide
  unfold Packet.encode
  rw [header_agrees]
  change (if MAX_PACKET_SIZE <
    (⟨(challenge.iv.toList ++ mask challenge.peer challenge.iv challenge.headerBytes ++ []).toArray⟩ :
      ByteArray).size then _ else _) = _
  simp only [List.append_nil, mask_agrees]
  change (if MAX_PACKET_SIZE < challenge.wireBytes.size then _ else _) = _
  rw [if_neg (Nat.not_lt.mpr enough)]
  change Except.ok (⟨(challenge.iv.toList ++ mask challenge.peer challenge.iv
    challenge.headerBytes ++ []).toArray⟩ : ByteArray) = .ok challenge.wireBytes
  rw [List.append_nil, mask_agrees]
  rfl

/-- The queue's endpoint padding belongs to the core ABI. The wire packet
contains the IV and masked header without action padding. -/
def reference (capacity used : Nat) (challenge : Challenge) : Option SendPacket.Send :=
  ((challenge.packet.encode challenge.peer).toOption).bind fun packet =>
    SendPacket.reference capacity used challenge.destination challenge.padding packet

theorem reference_agrees (capacity used : Nat) (challenge : Challenge) :
    reference capacity used challenge =
      SendPacket.reference capacity used challenge.destination challenge.padding challenge.wireBytes := by
  rw [reference, wire_agrees]
  rfl

theorem action_size (challenge : Challenge) : SendPacket.length challenge.wireBytes.size = 120 := by
  rw [wire_size]
  decide

theorem reference_short (capacity used : Nat) (challenge : Challenge)
    (short : capacity - Action.bufferHeader - used < 120) :
    reference capacity used challenge = none := by
  rw [reference_agrees]
  unfold SendPacket.reference
  rw [action_size, Action.reference_short short]
  rfl

theorem reference_fits (capacity used : Nat) (challenge : Challenge)
    (enough : 120 ≤ capacity - Action.bufferHeader - used) :
    reference capacity used challenge = some
      ⟨⟨Action.bufferHeader + used, 120, used + 120, SendPacket.kind⟩,
        challenge.destination, challenge.padding, challenge.wireBytes⟩ := by
  rw [reference_agrees]
  unfold SendPacket.reference
  rw [action_size, Action.reference_fits enough]
  rfl

end Discv5.SendWhoareyou
