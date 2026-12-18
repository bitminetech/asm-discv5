import ImportedProofs.Discv5OnMessagePacket.Saves

namespace Discv5.OnMessagePacket
open SendMessage (Layout)
open PacketEncode (SameBytes)
open Arm64 (Memory)

def Intact (l : Layout) (m n : Memory) :=
  ∀ q, PacketData l q → n.read8 q = m.read8 q

variable {l : Layout} {m n t : Memory} {d : SendMessage.Input}

theorem Intact.refl (l : Layout) (m : Memory) : Intact l m m := fun _ _ => rfl

theorem Intact.trans (a : Intact l m n) (b : Intact l n t) : Intact l m t :=
  fun q h => (b q h).trans (a q h)

theorem Intact.scratch (a : Intact l m n) (v : l.Valid d) : SameBytes m n l.scratch :=
  ⟨v.scratch.1,fun _ h => a _ (.inl h)⟩

theorem Intact.state (a : Intact l m n) (v : l.Valid d) : SameBytes m n l.stateArea :=
  ⟨v.state.1,fun _ h => a _ (.inr (.inr h))⟩

theorem Intact.actions (a : Intact l m n) (v : l.Valid d) : SameBytes m n l.actions :=
  ⟨v.actions.1,fun _ h => a _ (.inr (.inl h))⟩

theorem Intact.scan (a : Intact l m n) : ScanFrame l m n := fun q h _ _ => a q h

theorem packet_stack {q : Word} (v : l.Valid d) (h : PacketData l q) : ¬l.stack.Contains q := by
  intro st
  rcases h with work|queue|state
  · exact v.stackScratch q ⟨st,work⟩
  · exact v.stackActions q ⟨st,queue⟩
  · exact v.stackState q ⟨st,state⟩

end Discv5.OnMessagePacket
