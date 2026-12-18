import ImportedProofs.Discv5OnMessagePacket.Intact

namespace Discv5.OnMessagePacket
open Crypto.Baseline (Address)
open SendMessage (Layout Within)
open PacketEncode (SameBytes)
open Arm64 (Memory)

/-- Values that survive local control transfers and the session lookup. -/
def Retained (l : Layout) (q : Address) := PacketData l q ∨ (saves l).Contains q

variable {l : Layout} {q sp : Address} {d : SendMessage.Input} {m n : Memory}

theorem retained_frame (v : l.Valid d) (h : ∀ q, Retained l q → n.read8 q = m.read8 q) :
    Intact l m n ∧ SameBytes m n (saves l) :=
  ⟨fun q a => h q (.inl a), (saves_inside v).1, fun q a => h q (.inr a)⟩

theorem local_slice (v : l.Valid d) {depth : Nat} (size : depth ≤ 3968)
    (ptr : sp = callSP l) : depth ≤ sp.toNat ∧ Within (childArea sp depth) l.stack := by
  refine stack_slice v sp (saveDepth l + l.linkBytes) depth ?_ ptr
  cases h : l.isa <;> simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,
    PacketEncode.Frame.linkSize,PacketEncode.Frame.depth,saveDepth,h] <;> omega

theorem retained_outside (v : l.Valid d) {depth : Nat} (size : depth ≤ 3968)
    (ptr : sp = callSP l) (keep : Retained l q) : ¬(childArea sp depth).Contains q := by
  obtain ⟨below,sub⟩ := local_slice v size ptr
  rcases keep with data | saved
  · exact fun h => packet_stack v data (sub.2 _ h)
  · exact saves_child v saved below ptr

end Discv5.OnMessagePacket
