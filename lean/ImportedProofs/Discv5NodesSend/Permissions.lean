import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5NodesSend.Space

namespace Discv5.NodesSend
open SendMessage
open Crypto.Baseline (Address)

def privateByte (l : Layout) (q : Address) := (outer l).Contains q ∨ Reply.privateByte l q

structure Compatible (l : Layout) (code read write : Address → Prop) : Prop where
  shared : ∀ q, code q → ¬ write q
  separate : ∀ q, privateByte l q → ¬ read q ∧ ¬ write q

theorem Compatible.child {l : Layout} {code read write : Address → Prop}
    (peer : Compatible l code read write) :
    Reply.Compatible l (loan l code) read write :=
  ⟨fun q h => h.elim (peer.shared q) (fun a => (peer.separate q (.inl a)).2),
   fun q h => peer.separate q (.inr h)⟩

theorem private_stack {l : Layout} {q : Address} (h : nested l q) : privateByte l q :=
  .inr (h.elim Or.inl (fun t => .inr (.inl t)))

theorem private_scratch {l : Layout} {q : Address} (h : l.scratch.Contains q) : privateByte l q :=
  .inr (.inr (.inr (.inr (.inl h))))

end Discv5.NodesSend
