import ImportedProofs.Discv5OnMessagePacket.MintLoans
import ImportedProofs.Discv5OnMessagePacket.Retained

namespace Discv5.OnMessagePacket

open SendMessage (Layout Within offset_within)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open Crypto.Baseline (Address Region)

variable {l : Layout} {j : Nat} {q : Address} {m n : Memory} {d : SendMessage.Input}

/-- Only the allocated challenge cell and random counter are lent for
    writing outside the callee's private stack. -/
def MintKeep (l : Layout) (j : Nat) (m n : Memory) : Prop :=
  ∀ q, Retained l q → ¬(challengeSlot l j).Contains q → ¬l.cursor.Contains q →
    n.read8 q = m.read8 q

theorem MintKeep.areas (keep : MintKeep l j m n) (v : l.Valid d) (bound : j < 32) :
    SameBytes m n l.scratch ∧ SameBytes m n l.actions ∧ SameBytes m n (saves l) := by
  have slot := (challenge_slot v bound).1
  have counter : Within l.cursor l.stateArea :=
    offset_within v.state.1 (by change 144+8 ≤ 245392; decide) (by decide)
  refine ⟨⟨v.scratch.1,fun q h => keep q (.inl (.inl h)) ?_ ?_⟩,
    ⟨v.actions.1,fun q h => keep q (.inl (.inr (.inl h))) ?_ ?_⟩,
    ⟨(saves_inside v).1,fun q h => keep q (.inr h) ?_ ?_⟩⟩
  · exact fun hit => v.stateScratch q ⟨slot.2 q hit,h⟩
  · exact fun hit => v.stateScratch q ⟨counter.2 q hit,h⟩
  · exact fun hit => v.stateActions q ⟨slot.2 q hit,h⟩
  · exact fun hit => v.stateActions q ⟨counter.2 q hit,h⟩
  · exact fun hit => saves_private v h (.inr (.inr (slot.2 q hit)))
  · exact fun hit => saves_private v h (.inr (.inr (counter.2 q hit)))

end Discv5.OnMessagePacket
