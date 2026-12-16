import ImportedProofs.Discv5PacketEncode.CheckedTotal
import Models.Discv5PacketEncodeLanding

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

theorem nativeCheck_landing (flag count message cap : Word64) :
    nativeCheck flag count message cap =
      landing Choice.invalid .short (fun h t => .write h.toNat t.toNat) flag count message cap := by
  rw [← checkedTotal_native]
  unfold landing
  cases authWord flag count <;> rfl

def Choice.select {α : Type} (invalid short write : α) : Choice → α
  | .invalid => invalid
  | .short => short
  | .write .. => write

theorem select_native {α : Type} (invalid short write : α) (flag n message cap : Word64) :
    Choice.select invalid short write (nativeCheck flag n message cap) =
      landing invalid short (fun _ _ => write) flag n message cap := by
  rw [nativeCheck_landing,landing_map (Choice.select invalid short write)]
  rfl

theorem status_native (flag n message cap : Word64) :
    (nativeCheck flag n message cap).status = exitCode flag n message cap := by
  rw [nativeCheck_landing,landing_map Choice.status]
  rfl

theorem Layout.site_correct {α : Type} (l : Layout) (i : Input) (invalid short write : α) :
    (l.statusChoice i).select invalid short write =
      landing invalid short (fun _ _ => write) i.flag.toBitVec l.recordCount
        (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes) := by
  exact select_native _ _ _ _ _ _ _

end Discv5.PacketEncode
