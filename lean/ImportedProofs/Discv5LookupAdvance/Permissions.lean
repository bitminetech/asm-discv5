import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5LookupAdvance.Result

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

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

end Discv5.LookupAdvance
