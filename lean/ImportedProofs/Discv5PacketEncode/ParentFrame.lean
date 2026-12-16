import ImportedProofs.Discv5PacketEncode.ClearPrefix
import ImportedProofs.Discv5PacketEncode.WireAppend

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open Segment (Inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

variable {m n u : Memory} {l : Layout} {f : Frame} {i : Input} {a : Authdata}
    {text : Address → Prop} {d : Region} {j : Fin 8}

/-- Bytes of the original state outside the output, the shared regions
    (including code), the saved registers and the incoming return slot. -/
structure ReturnFrame (l : Layout) (f : Frame) (text : Address → Prop)
    (m n : Memory) : Prop where
  shared : ∀ p, (packetScope l f text).shared p → n.read8 p = m.read8 p
  input : SameBytes m n l.inputArea
  saved : SameBytes m n f.saved
  link : SameBytes m n f.parentLink

/-- Only the x86-64 tail-pointer save changes the metadata after preflight. -/
structure BodyFrame (l : Layout) (f : Frame) (text : Address → Prop)
    (m n : Memory) : Prop extends ReturnFrame l f text m n where
  metadata : SameBytes m n f.metadata

theorem ReturnFrame.join (first : ReturnFrame l f text m n) (next : ReturnFrame l f text n u) :
    ReturnFrame l f text m u :=
  ⟨fun p h => (next.shared p h).trans (first.shared p h),first.input.trans next.input,
    first.saved.trans next.saved,first.link.trans next.link⟩

theorem BodyFrame.join (first : BodyFrame l f text m n) (next : BodyFrame l f text n u) :
    BodyFrame l f text m u :=
  ⟨first.toReturnFrame.join next.toReturnFrame,first.metadata.trans next.metadata⟩

theorem BodyFrame.refl (w : Workspace l f i text) (m : Memory) : BodyFrame l f text m m := by
  have slots := f.areas
  obtain ⟨_,_,_,_,_,metadata,saved,link⟩ := slots
  refine ⟨⟨fun _ _ => rfl,.refl m w.valid.inputArea_valid,?_,?_⟩,?_⟩
  · rw [← saved]; exact .refl _ (w.stack.area_address 6).2.1
  · rw [← link]; exact .refl _ (w.stack.area_address 7).2.1
  · rw [← metadata]; exact .refl _ (w.stack.area_address 5).2.1

theorem Retained.return_frame (same : Retained l f text j m.read8 n.read8)
    (w : Workspace l f i text) (bound : j.val ≤ 5) :
    ReturnFrame l f text m n := by
  obtain ⟨_,_,_,_,_,_,saved,link⟩ := f.areas
  have slots := (same.ranges w).2.2
  refine ⟨same.shared w,(same.inputs w).fixed,?_,?_⟩
  · rw [← saved]; exact slots 6 (by decide) (by omega)
  · rw [← link]; exact slots 7 (by decide) (by omega)

theorem Retained.body_frame (same : Retained l f text j m.read8 n.read8)
    (w : Workspace l f i text) (bound : j.val ≤ 4) :
    BodyFrame l f text m n := by
  exact ⟨same.return_frame w (by omega),(same.ranges w).2.2 5 (by decide) (by omega)⟩

theorem WriteFrame.outside_stack (run : WriteFrame l f text m n d)
    (w : Workspace l f i text)
    (outside : ∀ p, d.Contains p → l.output.Contains p ∨ l.packet.Contains p) :
    BodyFrame l f text m n := by
  have out : Inside l.output l.header := Segment.slice (off := 528) (count := 536)
    w.valid.header.1 (by simp [Layout.header])
  have apart : l.inputArea.Disjoint d := by
    rintro p ⟨x,y⟩
    rcases outside p y with h | h
    · exact l.input_disjoint w.valid p ⟨x,h⟩
    · exact w.valid.statePrivate l.packet (by simp) p ⟨l.input_subset p x,h⟩
  have privateDst (p) (h : d.Contains p) : (packetScope l f text).exclusive p := by
    rcases outside p h with x | x
    · exact .inr (.inl (out.2 p x))
    · exact .inr (.inr x)
  have slots (k : Fin 8) (ne : k ≠ 1) : SameBytes m n (f.area k) := by
    apply run.stack_slot w.stack ne
    rintro p ⟨x,y⟩
    have stk := (w.stack.area_address k).2.2 p x
    rcases outside p y with h | h
    · exact w.header p ⟨stk,out.2 p h⟩
    · exact w.packet p ⟨stk,h⟩
  obtain ⟨_,_,_,_,_,_,saved,link⟩ := f.areas
  exact ⟨⟨run.shared w privateDst,(run.inputs w privateDst apart).fixed,
    by rw [← saved]; exact slots 6 (by decide),
    by rw [← link]; exact slots 7 (by decide)⟩,slots 5 (by decide)⟩

theorem WriteFrame.clear_frame {off count : Nat}
    (run : WriteFrame l f text m n (clearWrite l off count))
    (w : Workspace l f i text) (lo : 528 ≤ off) (hi : off + count ≤ 1064) :
    BodyFrame l f text m n := by
  have out : Inside l.output l.header := Segment.slice (off := 528) (count := 536)
    w.valid.header.1 (by simp [Layout.header])
  have sub := Segment.slice (off := off - 528) (count := count) out.1
    (by change _ ≤ 536; omega)
  have addr : l.output.base + BitVec.ofNat 64 (off - 528) = l.head + BitVec.ofNat 64 off := by
    change l.head + BitVec.ofNat 64 528 + _ = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le lo]
  rw [addr] at sub
  exact run.outside_stack w (fun p h => .inl (sub.2 p h))

theorem WriteFrame.packet_frame {off count : Nat}
    (run : WriteFrame l f text m n (packetWrite l off count))
    (w : Workspace l f i text) (room : off + count ≤ l.packet.bytes) :
    BodyFrame l f text m n :=
  run.outside_stack w (fun p h => .inr ((Segment.slice w.valid.packet.1 room).2 p h))

end Discv5.PacketEncode
