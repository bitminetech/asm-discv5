import ImportedProofs.Discv5LookupAdvance.X86_64Tally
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

def resetEvents (base : Address) (l : Layout) (i : Input) :=
  countTrace base (lookupArea l i.lookup).base ++ resetPassTrace base

theorem restart (o : Start l i peers d code initial)
    (h : Counting l i code initial i.candidates.length i.pending s)
    (data : Round l i peers (byteView initial.mem) d code (beginSearch i) 0 (byteView s.mem))
    (guard : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (resetEvents initial.rip l i) t ∧
      Searching l i code initial 0 (beginSearch i) (sitePC initial.rip 32) t ∧
      Round l i peers (byteView initial.mem) d code (beginSearch i) 0 (byteView t.mem) ∧
      (byteView t.mem) = (byteView s.mem) := by
  let n := BitVec.ofNat 64 i.candidates.length
  let u := countState initial.rip n n s
  have keep := travel_countState s initial.rip n n
  obtain ⟨a,cu⟩ := count_bound o h.toIndexed h.posReg data.table.header guard
  rw [count_last] at cu
  obtain ⟨b',ct⟩ := resetPass_run o.entry (cu.toPinned.cursor o guard)
  have step := travel_resetPass u initial.rip
  refine ⟨_,a.append b',⟨step.pins cu ct.pc,rfl,h.totalReg,rfl⟩,data,rfl⟩

end Discv5.LookupAdvance.X86_64
