import ImportedProofs.Discv5OnMessagePacket.Retained

namespace Discv5.OnMessagePacket
open Crypto.Baseline (Address)
open Arm64 (Memory)
open PacketEncode (SameBytes)
open SendMessage (Layout)

variable {l : Layout} {m n : Memory} {d : SendMessage.Input}

def SendKeep (l : Layout) (m n : Memory) : Prop :=
  SameBytes m n l.stateArea ∧ SameBytes m n (saves l)

theorem send_keep (v : l.Valid d)
    (outside : ∀ q, Retained l q → ¬l.scratch.Contains q → ¬l.actions.Contains q →
      n.read8 q = m.read8 q) : SendKeep l m n :=
  ⟨⟨v.state.1,fun q h => outside q (.inl (.inr (.inr h)))
    (fun ctx => v.stateScratch q ⟨h,ctx⟩) (fun act => v.stateActions q ⟨h,act⟩)⟩,
   ⟨(saves_inside v).1,fun q h => outside q (.inr h)
    (fun ctx => saves_private v h (.inl ctx))
    (fun act => saves_private v h (.inr (.inl act)))⟩⟩

end Discv5.OnMessagePacket
