import ImportedProofs.Discv5PacketEncode.Touch
import ImportedProofs.Discv5PacketEncode.OwnedWord

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)

namespace Touch.Allowed
variable {l : Layout} {f : Frame} {i : Input} {image : Address → Prop}
    {off : Nat} {wr : Bool}

theorem work (w : Workspace l f i image)
    (room : off + 8 ≤ f.privateSize) (multiple : off % 8 = 0) :
    Allowed l f image (.data wr (f.workingSP + BitVec.ofNat 64 off) 8) := by
  have word := OwnedWord.stack (off := off) w room multiple
  intro j hj
  dsimp only
  split
  · exact word.owned j hj
  · exact .inr (word.owned j hj)

theorem calleeLink (w : Workspace l f i image) (arch : f.isa = .x86_64) :
    Allowed l f image (.data true (f.workingSP - 8#64) 8) := by
  have loc : f.workingSP - 8#64 = f.low + BitVec.ofNat 64 1536 := by
    rw [Frame.low,Frame.workingSP,Frame.privateSize,Frame.depth,arch]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  rw [loc]
  exact stack (off := 1536) w (by rw [Frame.depth,Frame.linkSize,arch]; decide)

theorem returnLink (w : Workspace l f i image) (arch : f.isa = .x86_64) :
    Allowed l f image (.data false f.sp 8) := by
  have loc : f.low + BitVec.ofNat 64 3968 = f.sp := by
    rw [Frame.low,Frame.depth,arch]
    exact BitVec.sub_add_cancel _ _
  have ok := stack (wr := false) (off := 3968) (n := 8) w
    (by rw [Frame.depth,Frame.linkSize,arch]; decide)
  rw [loc] at ok
  exact ok

end Touch.Allowed

end Discv5.PacketEncode
