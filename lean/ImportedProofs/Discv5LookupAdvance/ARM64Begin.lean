import ImportedProofs.Discv5LookupAdvance.ARM64Divide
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

def atCount (base : Address) (l : Layout) (i : Input) (s : State) :=
  indexed base (lookupArea l i.lookup).base (l.state + 238000) (table base l.state s)

def countingTrace (base : Address) (l : Layout) :=
  tableTrace base l.scratch.base ++ indexTrace base

theorem index_begin (o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.pc 11) s)
    (guard : Guard initial s)
    (save : SaveFrame l code initial.mem s.mem)
    (grant : s.mem.canRead (l.scratch.base+8#64) 8 = true) :
    let t := atCount initial.pc l i s
    Replay initial.pc (continuation initial) s (countingTrace initial.pc l) t ∧ Counting l i code initial 0 0 t ∧
      SaveFrame l code initial.mem t.mem := by
  have core := ((save.same o.space).next o.state).data
  obtain ⟨first,ct⟩ := table_run o.entry (h.cursor o guard) h.work grant core.state
  obtain ⟨second,_⟩ := index_run (origin := l.state+238000) o.entry ct h.lookup rfl
  exact ⟨first.append second,⟨⟨⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.lookup⟩,
    lookup_index l i.lookup⟩,rfl,rfl⟩,save⟩

end Discv5.LookupAdvance.ARM64
