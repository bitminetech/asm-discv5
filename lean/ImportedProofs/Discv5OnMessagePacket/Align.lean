import ImportedProofs.Discv5OnMessagePacket.Retained

namespace Discv5.OnMessagePacket
open SendMessage (Layout)

theorem child_alignment {l : Layout} {d : SendMessage.Input} (v : l.Valid d) :
    (callSP l).toNat % 16 = l.linkBytes := by
  have fit := (save_depth l).trans v.stackRoom
  have align := v.stackAlign
  rw [callSP,lower_stack v (save_depth l)]
  cases arch : l.isa <;> simp [saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
    at fit align ⊢ <;> omega

theorem resume_call {l : Layout} (arch : l.isa ≠ .x86_64) :
    resumeSP l = callSP l ∧ callSP l = l.childSP := by
  cases h : l.isa <;> simp [h,callSP,resumeSP,saveDepth,Layout.linkBytes,Layout.childSP,
    Layout.own,PacketEncode.Frame.linkSize] at arch ⊢

end Discv5.OnMessagePacket
