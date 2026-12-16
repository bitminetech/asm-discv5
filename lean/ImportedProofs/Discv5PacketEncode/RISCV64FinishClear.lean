import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.ClearPrefix
import ImportedProofs.Discv5PacketEncode.RISCV64ListFrame

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem publish_clear (linked : LinkedImage) (p : Placement) (base : Address) (s : Machine)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (unique : UniqueBacking p l f text)
    (mapping : HeaderMapping p (l.head + 528#64))
    (prior : ClearPrefix (ramView p s) l i (i.iv.toList ++ headerBytes i a)) :
    let t := aadListState linked p s base l.head (BitVec.ofNat 64 (clear i a).size)
    BodyFrame l f text (ramView p s) (ramView p t) ∧
    Staged (ramView p t) l i a := by
  have fit := Segment.slice (off := 528) (count := 24) w.valid.header.1 (by simp [Layout.header])
  have bound := sizes.shortBound
  have run := aadList_frame (l := l) (f := f) (text := text) linked p s base l.head (BitVec.ofNat 64 (clear i a).size)
    mapping unique (fun y h => .inr (.inl (fit.2 y h))) fit.1
  have words := aadList_descriptor linked p s base l.head (BitVec.ofNat 64 (clear i a).size) mapping
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at words
  exact ⟨WriteFrame.clear_frame (off := 528) (count := 24) run w (by decide) (by decide),
    prior.finish w sizes run words⟩

end Discv5.PacketEncode.RISCV64
