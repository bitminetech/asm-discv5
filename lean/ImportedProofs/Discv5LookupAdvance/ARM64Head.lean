import ImportedProofs.Discv5LookupAdvance.ARM64Pins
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

theorem Start.head (o : Start l i peers d code initial) :
    Pinned l i code initial (sitePC initial.pc (activeNext i.active)) (boot initial i) := by
  have sp := (setup_cursor initial).2.1
  refine ⟨rfl,?_,o.work,rfl,o.entry.running,fun _ _ => rfl,o.peer⟩
  exact sp.trans o.sp

end Discv5.LookupAdvance.ARM64
