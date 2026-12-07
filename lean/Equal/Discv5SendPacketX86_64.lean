import Proofs.Discv5SendPacketX86_64Contract
import Equal.Discv5ActionX86_64
import Equal.Discv5CopyX86_64

theorem X86_64.discv5_send_packet.equal : Discv5.Baseline.Equal Discv5.SendPacket.X86_64.requirements :=
  Discv5.SendPacket.X86_64.equal_contract X86_64.discv5_action.equal X86_64.discv5_copy.equal
