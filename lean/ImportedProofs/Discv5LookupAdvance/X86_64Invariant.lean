import ImportedProofs.Discv5LookupAdvance.X86_64DonePost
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

def Selected (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu)
    (j : Fin 16) (progress : Progress) (cand : Candidate) (s : Cpu) :=
  i.candidates[j.val]? = some cand ∧ eligible cand = true ∧
    Round l i peers (byteView initial.mem) d code progress j.val (byteView s.mem)

def Inv (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .active, s =>
    Pinned l i code initial (sitePC initial.rip 11) s ∧
    SaveFrame l code (byteView initial.mem) (byteView s.mem) ∧
    i.active ≠ 0
  | .count pos acc, s =>
    Counting l i code initial pos acc s ∧
    Round l i peers (byteView initial.mem) d code (beginSearch i) 0 (byteView s.mem)
  | .query pos pr, s =>
    Searching l i code initial pos pr (sitePC initial.rip 32) s ∧
    Round l i peers (byteView initial.mem) d code pr pos (byteView s.mem)
  | .delayed j pr, s =>
    Searching l i code initial j.val pr (sitePC initial.rip 56) s ∧
    Round l i peers (byteView initial.mem) d code pr j.val (byteView s.mem)
  | .distance j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.rip 40) s ∧
    Selected l i peers d code initial j pr cand s
  | .pack j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.rip 43) s ∧
    DistanceRegs l i j cand s ∧ Selected l i peers d code initial j pr cand s
  | .request j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.rip 48) s ∧
    RequestRegs l i j cand s ∧ Selected l i peers d code initial j pr cand s
  | .result j pr cand, s =>
    Focus l i code initial j pr (sitePC initial.rip 51) s ∧
    s.regs.rax = (returned l pr.free) ∧
    Answer l i peers (byteView initial.mem) d code pr j cand (byteView s.mem)
  | .next j pr, s =>
    Searching l i code initial j.val pr (sitePC initial.rip 57) s ∧
    Round l i peers (byteView initial.mem) d code pr (j.val+1) (byteView s.mem)
  | .clear, s =>
    Pinned l i code initial (sitePC initial.rip 62) s ∧
    Closing l i d code (byteView initial.mem) (byteView s.mem)
  | .emit, s =>
    Pinned l i code initial (sitePC initial.rip 63) s ∧
    Emitting l i d code (byteView initial.mem) (byteView s.mem)
  | .leave, s =>
    Pinned l i code initial (sitePC initial.rip 67) s ∧
    Outcome l i peers d code (byteView initial.mem) (byteView s.mem) (reference i)
  | .done, s =>
    Returned initial s ∧ Outcome l i peers d code (byteView initial.mem) (byteView s.mem) (reference i) ∧
    ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q

end Discv5.LookupAdvance.X86_64
