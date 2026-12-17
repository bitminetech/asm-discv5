import ImportedProofs.Discv5LookupAdvance.ARM64Handoff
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

theorem dist_approach (o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.pc 46) s)
    (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (lookup_distancesEvents initial.pc) (lookup_distancesCall initial.pc s) := by
  exact lookup_distances_call o.entry (h.toPinned.cursor o guard)

theorem request_approach (o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.pc 53) s)
    (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (request_startEvents initial.pc) (request_startCall initial.pc s) := by
  exact request_start_call o.entry (h.toPinned.cursor o guard)

theorem emit_approach (o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.pc 67) s)
    (guard : Guard initial s)
    (data : Emitting l i d code initial.mem s.mem)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+40) 8 = true) :
    Replay initial.pc (continuation initial) s (emit_doneEvents initial.pc (lookupArea l i.lookup).base) (emit_doneCall initial.pc i.found s) := by
  exact emit_done_call o.entry (h.cursor o guard) h.lookup grant data.ready.found

end Discv5.LookupAdvance.ARM64
