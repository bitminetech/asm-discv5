import ImportedProofs.Discv5LookupAdvance.ARM64Guard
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

theorem lookup_difference (l : Layout) (k : Fin 4) :
    (lookupArea l k).base - (l.state + 238000) = BitVec.ofNat 64 (1848*k.val) := by
  change l.state + BitVec.ofNat 64 (238000 + 1848*k.val) - (l.state + 238000) = _
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  change ((l.state + 238000) + BitVec.ofNat 64 (1848*k.val) - (l.state + 238000)) = _
  rw [BitVec.add_comm (l.state + 238000),BitVec.add_sub_cancel]

end Discv5.LookupAdvance.ARM64
