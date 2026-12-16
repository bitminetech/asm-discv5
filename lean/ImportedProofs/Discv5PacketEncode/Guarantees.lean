import ImportedProofs.Discv5PacketEncode.Landing

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

def Choice.guarantees (invalid short : Prop) (write : Word64 → Word64 → Prop) : Choice → Prop
  | .invalid => invalid
  | .short => short
  | .write h t => write (BitVec.ofNat 64 h) (BitVec.ofNat 64 t)

theorem Layout.guarantees_correct (l : Layout) (i : Input)
    (invalid short : Prop) (write : Word64 → Word64 → Prop) :
    (l.statusChoice i).guarantees invalid short write =
      landing invalid short write i.flag.toBitVec l.recordCount
        (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes) := by
  unfold Layout.statusChoice
  rw [nativeCheck_landing,landing_map (Choice.guarantees invalid short write)]
  simp only [Choice.guarantees,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Discv5.PacketEncode
