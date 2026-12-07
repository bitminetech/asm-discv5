import Proofs.Discv5SendPacketARM64Contract
import Equal.Discv5ActionARM64
import Equal.Discv5CopyARM64

theorem ARM64.discv5_send_packet.equal : Discv5.Baseline.Equal Discv5.SendPacket.ARM64.requirements :=
  Discv5.SendPacket.ARM64.prove ARM64.discv5_action.equal ARM64.discv5_copy.equal
