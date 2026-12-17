import ImportedProofs.Discv5RequestEnd.Eviction
import ImportedProofs.Discv5LookupStart.Permissions

namespace Discv5.RequestEnd
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Address Region)
open LookupAdvance (StateAt Identified Peers LookupEdit lookupArea candidateArea lookup_inside
  Header Remaining flagArea nodeArea headArea flag_in node_in head_in flag_base Unchanged)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Peers} {d : SendMessage.Input}
  {m n t : Memory} {code : Address → Prop} {j : Fin 16} {k : Fin 4}

def InRange (i : Input) : Op → Prop
  | .body (.capture n) | .body (.good n) | .body (.bad n) => n < NodeFind.slotCount
  | .body (.respond n) => i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ candidate i = some n
  | _ => True

theorem range_route (i : Input) : ∀ op ∈ route i, InRange i op := by
  unfold route
  by_cases purpose : i.purpose = 2
  · rw [if_pos purpose]
    cases hit : peer i with
    | none => simp [peerOps,InRange]
    | some n =>
      have small := (peer_bound hit).1
      simp only [peerOps]
      (repeat' split) <;> simp [InRange,small]
  rw [if_neg purpose]
  unfold lookupOps
  split
  · rename_i one
    split
    · rename_i active
      change i.lookup.active ≠ 0#64 at active
      cases hit : candidate i <;> simp [InRange,one,active,hit]
    · simp [InRange]
  · simp [InRange]

end Discv5.RequestEnd
