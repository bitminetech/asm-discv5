import ImportedProofs.Discv5OnFindNode.Space
import ImportedProofs.Discv5NodesPack.Permissions

namespace Discv5.OnFindNode
open SendMessage (Layout)
open Crypto.Baseline (Address)

def privateByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ NodesPack.privateByte l q

structure Compatible (l : Layout) (code read write : Address → Prop) : Prop where
  shared : ∀ q, code q → ¬ write q
  separate : ∀ q, privateByte l q → ¬ read q ∧ ¬ write q

theorem Compatible.child {l : Layout} {code read write : Address → Prop}
    (peer : Compatible l code read write) :
    NodesPack.Compatible l (borrow l code) read write :=
  ⟨fun q h => h.elim (peer.shared q) (fun a => (peer.separate q (.inl a)).2),
   fun q h => peer.separate q (.inr h)⟩

def InRange (l : Layout) (i : Input) : Op → Prop
  | .body .kind => field l i.query ≠ 0#64
  | .body .parse => ∃ xs, operands i.query = some xs
  | .item j _ => j < (shape i.query).records
  | .body (.compare n) | .body (.insert n) | .body (.next n)
  | .body (.self n) | .body (.put n) => n < 16
  | .body (.marker j) | .body (.live j) => j < 442
  | _ => True

end Discv5.OnFindNode
