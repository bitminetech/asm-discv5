import ImportedProofs.Discv5LookupAdvance.Permissions
import ImportedProofs.Discv5LookupStart.Trail

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def privateByte (l : Layout) (q : Address) := (own l).Contains q ∨ LookupAdvance.privateByte l q

structure Compatible (l : Layout) (code read write : Address → Prop) : Prop where
  shared : ∀ q, code q → ¬ write q
  separate : ∀ q, privateByte l q → ¬ read q ∧ ¬ write q

theorem Compatible.child {l : Layout} {code read write : Address → Prop}
    (peer : Compatible l code read write) :
    LookupAdvance.Compatible l (borrow l code) read write :=
  ⟨fun q h => h.elim (peer.shared q) (fun a => (peer.separate q (.inl a)).2),
   fun q h => peer.separate q (.inr h)⟩

end Discv5.LookupStart
