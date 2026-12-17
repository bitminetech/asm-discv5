import ImportedProofs.Discv5OnPong.Facts
import ImportedProofs.Discv5OnPong.Space
import ImportedProofs.Discv5LookupStart.Permissions
import ImportedProofs.Discv5Reply.Permissions

namespace Discv5.OnPong
open SendMessage (Layout)
open Crypto.Baseline (Address)

def privateByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ LookupStart.privateByte l q ∨ Reply.privateByte (sendLayout l) q

structure Compatible (l : Layout) (code read write : Address → Prop) : Prop where
  shared : ∀ q, code q → ¬ write q
  separate : ∀ q, privateByte l q → ¬ read q ∧ ¬ write q

variable {l : Layout} {code read write : Address → Prop}

theorem Compatible.loan (peer : Compatible l code read write) :
    ∀ q, borrow l code q → ¬ write q :=
  fun q h => h.elim (peer.shared q) (fun a => (peer.separate q (.inl a)).2)

theorem Compatible.retire (peer : Compatible l code read write) :
    LookupStart.Compatible l (borrow l code) read write :=
  ⟨peer.loan,fun q h => peer.separate q (.inr (.inl h))⟩

theorem Compatible.request (peer : Compatible l code read write) :
    Reply.Compatible (sendLayout l) (borrow l code) read write :=
  ⟨peer.loan,fun q h => peer.separate q (.inr (.inr h))⟩

def InRange (l : Layout) (i : Input) (d : SendMessage.Input) : Op → Prop
  | .body .ipKind | .body .four | .body .payload => ipRoot l i.query ≠ 0#64
  | .body .writePort | .body .version => 80 ≤ d.capacity - 24 - d.used
  | .body .compare => peerOf i < NodeFind.slotCount
  | _ => True

end Discv5.OnPong
