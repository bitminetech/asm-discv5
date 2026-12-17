import ImportedProofs.Discv5LookupAdvance.Octets
import ImportedProofs.Discv5LookupAdvance.ARM64Return
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open LogDistance.ARM64 (readNodeId idWord)

theorem identity_word {q : Address} {id : LogDistance.NodeId}
    (h : Identified s.mem q id) (k : Nat) (hk : k < 4) :
    idWord s.mem q k = id.extractLsb' ((3-k)*64) 64 := by
  exact h.word k hk

theorem identity_value {q : Address} {id : LogDistance.NodeId}
    (h : Identified s.mem q id) : readNodeId s.mem q = id := by
  rw [readNodeId,identity_word h 0 (by decide),identity_word h 1 (by decide),
    identity_word h 2 (by decide),identity_word h 3 (by decide)]
  exact four_words id

end Discv5.LookupAdvance.ARM64
