import ImportedProofs.Discv5LookupAdvance.X86_64Handoff
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem dist_approach (o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.rip 40) s)
    (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (lookup_distancesEvents initial.rip (outer l).base) (lookup_distancesCall initial.rip s) := by
  rw [← h.toPinned.slot_base o]
  exact lookup_distances_call o.entry (h.toPinned.cursor o guard) (o.child .lookup_distances)

theorem request_approach (o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.rip 48) s)
    (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (request_startEvents initial.rip (outer l).base) (request_startCall initial.rip s) := by
  rw [← h.toPinned.slot_base o]
  exact request_start_call o.entry (h.toPinned.cursor o guard) (o.child .request_start)

theorem emit_approach (o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.rip 63) s)
    (guard : Guard initial s)
    (data : Emitting l i d code (byteView initial.mem) (byteView s.mem)) :
    Replay initial.rip (continuation initial) s (emit_doneEvents initial.rip (outer l).base (lookupArea l i.lookup).base) (emit_doneCall initial.rip i.found s) := by
  have word : s.mem.readSize .q ((lookupArea l i.lookup).base+40#64) = i.found := by
    rw [byteView_read64]
    exact data.ready.found
  rw [← h.slot_base o]
  exact emit_done_call o.entry (h.cursor o guard) h.lookup word (o.child .emit_done)

end Discv5.LookupAdvance.X86_64
