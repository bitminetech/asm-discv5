import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.RISCV64Slots

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem publish_mask (linked : LinkedImage) (p : Placement) (base : Address) (s : Machine)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (unique : UniqueBacking p l f text)
    (mapping : HeaderMapping p l.packet.base)
    (masked : Masked (ramView p s) l f i a) :
    let t := wireListState linked p s base l.packet.base (BitVec.ofNat 64 (resultBytes i a).size)
    BodyFrame l f text (ramView p s) (ramView p t) ∧
    WireStart (ramView p t) l f i a := by
  have fit := descriptor_inside l.packet w.valid.packet.1 (by have := sizes.packet_room; omega)
  have bound := sizes.wireBound
  have run := wireList_frame (l := l) (f := f) (text := text) linked p s base l.packet.base (BitVec.ofNat 64 (resultBytes i a).size)
    mapping unique (fun y h => .inr (.inr (fit.2 y h))) fit.1
  have words := wireList_descriptor linked p s base l.packet.base (BitVec.ofNat 64 (resultBytes i a).size) mapping l.packet.bytes
    masked.capacity
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at words
  exact ⟨run.outside_stack w (fun p h => .inr (fit.2 p h)),masked.publish w sizes run words⟩

end Discv5.PacketEncode.RISCV64
