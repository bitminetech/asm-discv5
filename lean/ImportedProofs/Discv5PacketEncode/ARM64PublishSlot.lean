import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.ARM64Slots

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline (Address)
open Arm64

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem publish_mask (s : State)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (out : s.readReg64 (.gpr 23) = l.packet.base)
    (total : s.readReg64 (.gpr 26) = BitVec.ofNat 64 (resultBytes i a).size)
    (masked : Masked s.mem l f i a) :
    let t := wireListState s
    WireStart t.mem l f i a := by
  have fit := descriptor_inside l.packet w.valid.packet.1 (by have := sizes.packet_room; omega)
  have bound := sizes.wireBound
  have run := wireList_frame (l := l) (f := f) (text := text) s
    (by rw [out]; exact fit.1)
  have words := wireList_descriptor s l.packet.bytes
    (by rw [out]; exact masked.capacity)
  rw [out] at run words
  rw [total] at words
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at words
  exact masked.publish w sizes run words

end Discv5.PacketEncode.ARM64
