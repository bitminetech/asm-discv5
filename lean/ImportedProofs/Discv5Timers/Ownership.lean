import ImportedProofs.Discv5LookupStart.Permissions
import ImportedProofs.Discv5Timers.Range

namespace Discv5.Timers
open SendMessage (Layout)

/-- The wrapper, the common retirement and refresh frame, and the
    two smaller calls share a single allocation. Ownership includes
    each child's entire private area, even when its call is skipped. -/
def privateByte (l : Layout) (q : Word) :=
  (own l).Contains q ∨ LookupStart.privateByte l q ∨ Reply.privateByte (pingLayout l) q ∨
    LookupAdvance.privateByte (advanceLayout l) q

structure Compatible (l : Layout) (code read write : Word → Prop) : Prop where
  shared : ∀ q, code q → ¬ write q
  separate : ∀ q, privateByte l q → ¬ read q ∧ ¬ write q

variable {l : Layout} {code read write : Word → Prop}

theorem Compatible.borrowed (peer : Compatible l code read write) :
    ∀ q, borrow l code q → ¬ write q :=
  fun q h => h.elim (peer.shared q) (fun a => (peer.separate q (.inl a)).2)

theorem Compatible.children (peer : Compatible l code read write) :
    LookupStart.Compatible l (borrow l code) read write ∧
    Reply.Compatible (pingLayout l) (borrow l code) read write ∧
    LookupAdvance.Compatible (advanceLayout l) (borrow l code) read write :=
  ⟨⟨peer.borrowed,fun q h => peer.separate q (.inr (.inl h))⟩,
    ⟨peer.borrowed,fun q h => peer.separate q (.inr (.inr (.inl h)))⟩,
    ⟨peer.borrowed,fun q h => peer.separate q (.inr (.inr (.inr h)))⟩⟩

end Discv5.Timers
