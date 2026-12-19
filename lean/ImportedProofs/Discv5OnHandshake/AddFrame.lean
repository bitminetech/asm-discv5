import ImportedProofs.Discv5OnHandshake.RouteBind
import ImportedProofs.Discv5OnHandshake.Nodes

namespace Discv5.OnHandshake
open SendMessage (Layout)
open Arm64 (Memory)
open OnMessagePacket (Retained saves_inside saves_private)
open PacketEncode (SameBytes)
open Crypto.Baseline (Region)

def refresh (l : Layout) : Region := Layout.atOffset l.stateArea 168 8

def AddFrame (l : Layout) (m n : Memory) :=
  ∀ a, Retained l a → ¬(nodeTable l).Contains a → ¬(refresh l).Contains a → n.read8 a = m.read8 a

variable {l : Layout} {msg : SendMessage.Input} {m n : Memory}

theorem refresh_inside (v : l.Valid msg) : SendMessage.Within (refresh l) l.stateArea :=
  SendMessage.offset_within (off := 168) (n := 8) v.state.1
    (by change 168+8 ≤ 245392; decide) (by decide)

theorem AddFrame.saved (v : l.Valid msg) (f : AddFrame l m n) :
    SameBytes m n (OnMessagePacket.saves l) :=
  ⟨(saves_inside v).1, fun a h => f a (.inr h)
    (fun x => saves_private v h (.inr (.inr ((node_area v).2 a x))))
    (fun x => saves_private v h (.inr (.inr ((refresh_inside v).2 a x))))⟩

theorem AddFrame.workspace (v : l.Valid msg) (f : AddFrame l m n) : SameBytes m n l.scratch :=
  ⟨v.scratch.1,fun a h => f a (.inl (.inl h))
    (fun x => v.stateScratch a ⟨(node_area v).2 a x,h⟩)
    (fun x => v.stateScratch a ⟨(refresh_inside v).2 a x,h⟩)⟩

theorem AddFrame.queue (v : l.Valid msg) (f : AddFrame l m n) : SameBytes m n l.actions :=
  ⟨v.actions.1,fun a h => f a (.inl (.inr (.inl h)))
    (fun x => v.stateActions a ⟨(node_area v).2 a x,h⟩)
    (fun x => v.stateActions a ⟨(refresh_inside v).2 a x,h⟩)⟩

end Discv5.OnHandshake
