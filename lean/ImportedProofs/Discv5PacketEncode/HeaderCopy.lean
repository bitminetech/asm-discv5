import ImportedProofs.Discv5PacketEncode.HeaderOrder

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

/-- The six fixed-length field calls share a single callee interface. -/
inductive HeaderCopy : Field → HeaderPoint → HeaderPoint → Prop where
  | iv : HeaderCopy .clearIV .iv .protocol
  | nonce : HeaderCopy .nonce .nonce .width
  | sender : HeaderCopy .sender .sender .afterSender
  | signature : HeaderCopy .signature .signature .ephemeral
  | ephemeral : HeaderCopy .ephemeral .ephemeral .record
  | idNonce : HeaderCopy .idNonce .idNonce .sequence

theorem HeaderCopy.header {k j next} (edge : HeaderCopy k j next) : k ≠ .wireIV := by
  cases edge <;> decide

end Discv5.PacketEncode
