import ImportedProofs.Discv5LookupAdvance.ARM64DonePost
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

def Selected (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : State)
    (j : Fin 16) (progress : Progress) (cand : Candidate) (s : State) :=
  i.candidates[j.val]? = some cand ∧ eligible cand = true ∧
    Round l i peers initial.mem d code progress j.val s.mem

def Inv (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .active, s =>
    Pinned l i code initial (sitePC initial.pc 11) s ∧
    SaveFrame l code initial.mem s.mem ∧
    i.active ≠ 0
  | .count pos acc, s =>
    Counting l i code initial pos acc s ∧
    Round l i peers initial.mem d code (beginSearch i) 0 s.mem
  | .query pos pr, s =>
    Searching l i code initial pos pr (sitePC initial.pc 35) s ∧
    Round l i peers initial.mem d code pr pos s.mem
  | .delayed j pr, s =>
    Searching l i code initial j.val pr (sitePC initial.pc 61) s ∧
    Round l i peers initial.mem d code pr j.val s.mem
  | .distance j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.pc 46) s ∧
    Selected l i peers d code initial j pr cand s
  | .pack j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.pc 49) s ∧
    DistanceRegs l i j cand s ∧ Selected l i peers d code initial j pr cand s
  | .request j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.pc 53) s ∧
    RequestRegs l i j cand s ∧ Selected l i peers d code initial j pr cand s
  | .result j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.pc 56) s ∧
    s.readReg64 (.gpr 0) = (returned l pr.free) ∧
    Answer l i peers initial.mem d code pr j cand s.mem
  | .next j pr, s =>
    Searching l i code initial j.val pr (sitePC initial.pc 62) s ∧
    Round l i peers initial.mem d code pr (j.val+1) s.mem
  | .clear, s =>
    Pinned l i code initial (sitePC initial.pc 66) s ∧
    Closing l i d code initial.mem s.mem
  | .emit, s =>
    Pinned l i code initial (sitePC initial.pc 67) s ∧
    Emitting l i d code initial.mem s.mem
  | .leave, s =>
    Pinned l i code initial (sitePC initial.pc 71) s ∧
    Outcome l i peers d code initial.mem s.mem (reference i)
  | .done, s =>
    Returned initial s ∧ Outcome l i peers d code initial.mem s.mem (reference i) ∧
    ∀ q, code q → s.mem.read8 q = initial.mem.read8 q

end Discv5.LookupAdvance.ARM64
