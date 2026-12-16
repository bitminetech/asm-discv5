import ImportedProofs.Discv5Reply.Frame

namespace Discv5.Reply
open SendMessage
open Crypto.Baseline (Address)

def privateByte (l : Layout) (q : Address) := (upper l).Contains q ∨ privateArea l q

structure Compatible (l : Layout) (code read write : Address → Prop) : Prop where
  shared : ∀ q, code q → ¬ write q
  separate : ∀ q, privateByte l q → ¬ read q ∧ ¬ write q

theorem Compatible.child {l : Layout} {code read write : Address → Prop}
    (peer : Compatible l code read write) :
    SendMessage.Compatible l (loan l code) read write :=
  ⟨fun q h => h.elim (peer.shared q) (fun a => (peer.separate q (.inl a)).2),
   fun q h => peer.separate q (.inr h)⟩

end Discv5.Reply
