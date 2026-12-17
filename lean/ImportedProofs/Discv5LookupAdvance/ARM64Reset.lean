import ImportedProofs.Discv5LookupAdvance.ARM64Tally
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

def resetEvents (base : Address) (l : Layout) (i : Input) :=
  countTrace base (lookupArea l i.lookup).base ++ resetPassTrace base

theorem restart (o : Start l i peers d code initial)
    (h : Counting l i code initial i.candidates.length i.pending s)
    (data : Round l i peers initial.mem d code (beginSearch i) 0 s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (resetEvents initial.pc l i) t ∧
      Searching l i code initial 0 (beginSearch i) (sitePC initial.pc 35) t ∧
      Round l i peers initial.mem d code (beginSearch i) 0 t.mem ∧
      t.mem = s.mem := by
  let n := BitVec.ofNat 64 i.candidates.length
  let u := countState initial.pc n n s
  have keep := travel_countState s initial.pc n n
  obtain ⟨a,cu⟩ := count_bound o h.toIndexed h.posReg data.table.header guard grant
  rw [count_last] at cu
  obtain ⟨b',ct⟩ := resetPass_run o.entry (cu.toPinned.cursor o guard)
  have step := travel_resetPass u initial.pc
  refine ⟨_,a.append b',⟨step.pins cu ct.pc,rfl,h.totalReg,rfl⟩,data,rfl⟩

end Discv5.LookupAdvance.ARM64
