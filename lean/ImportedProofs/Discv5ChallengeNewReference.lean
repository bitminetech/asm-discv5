import EthLibPacket.Networking.Discv5.Packet
import Reference.Discv5ChallengeNew
import Proofs.Discv5StoreBEEthLib

namespace Discv5.ChallengeNew

open EthLibPacket.Networking.Discv5

def packet (i : Input) : Packet :=
  ⟨draw16 i.randomKey i.randomCounter,
    ⟨i.nonce, .whoareyou (draw16 i.randomKey (i.randomCounter + 1#64))
      (UInt64.ofNat (knownSequence i).toNat)⟩,
    .empty⟩

/-- Read the protocol's clear bytes as native bytes. `messageAd` encodes
exactly the stored IV and unmasked header of our empty WHOAREYOU packet. -/
def packetBytes (packet : Packet) : Except PacketError (List Byte) :=
  packet.messageAd.map (fun bytes => bytes.data.toList.map UInt8.toBitVec)

theorem packet_agrees (i : Input) :
    packetBytes (packet i) = .ok (reference i).clear := by
  have authSize : (EthLibPacket.Base.ByteOrder.toBE 2 24).toList = [0, 24] := by decide
  have be := StoreBE.ethlibEncode_eq_encode (knownSequence i) 8
  have packetBE : (EthLibPacket.Base.ByteOrder.toBE 8 (knownSequence i).toNat).toList.map UInt8.toBitVec =
      StoreBE.encode (knownSequence i) 8 := by
    change StoreBE.ethlibEncode (knownSequence i) 8 = _
    exact be
  simp [packetBytes, packet, Packet.messageAd, Header.encode, Authdata.encode,
    Authdata.flag, Authdata.fits, authSize, PROTOCOL_ID, VERSION, reference, clearBytes]
  change Except.ok (((draw16 i.randomKey i.randomCounter).toList ++ _).map UInt8.toBitVec) = _
  simp [packetBE]

end Discv5.ChallengeNew
