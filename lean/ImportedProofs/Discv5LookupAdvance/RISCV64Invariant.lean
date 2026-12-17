import ImportedProofs.Discv5LookupAdvance.RISCV64DonePost
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def Selected (p : Placement) (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine)
    (j : Fin 16) (progress : Progress) (cand : Candidate) (s : Machine) :=
  i.candidates[j.val]? = some cand ∧ eligible cand = true ∧
    Round l i peers (ramView p initial) d code progress j.val (ramView p s)

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .active, s =>
    Pinned p base l i code initial (sitePC base 18) s ∧
    SaveFrame l code (ramView p initial) (ramView p s) ∧
    i.active ≠ 0
  | .count pos acc, s =>
    Counting p base l i code initial pos acc s ∧
    Round l i peers (ramView p initial) d code (beginSearch i) 0 (ramView p s)
  | .query pos pr, s =>
    Searching p base l i code initial pos pr (sitePC base 41) s ∧
    Round l i peers (ramView p initial) d code pr pos (ramView p s)
  | .delayed j pr, s =>
    Searching p base l i code initial j.val pr (sitePC base 66) s ∧
    Round l i peers (ramView p initial) d code pr j.val (ramView p s)
  | .distance j pr cand, s =>
    Focus p base l i code initial j pr (sitePC base 51) s ∧
    Selected p l i peers d code initial j pr cand s
  | .pack j pr cand, s =>
    Focus p base l i code initial j pr (sitePC base 54) s ∧
    DistanceRegs l i j cand s ∧ Selected p l i peers d code initial j pr cand s
  | .request j pr cand, s =>
    Focus p base l i code initial j pr (sitePC base 58) s ∧
    RequestRegs l i j cand s ∧ Selected p l i peers d code initial j pr cand s
  | .result j pr cand, s =>
    Focus p base l i code initial j pr (sitePC base 61) s ∧
    s.regs.get? .x10 = some (returned l pr.free) ∧
    Answer l i peers (ramView p initial) d code pr j cand (ramView p s)
  | .next j pr, s =>
    Searching p base l i code initial j.val pr (sitePC base 67) s ∧
    Round l i peers (ramView p initial) d code pr (j.val+1) (ramView p s)
  | .clear, s =>
    Pinned p base l i code initial (sitePC base 71) s ∧
    Closing l i d code (ramView p initial) (ramView p s)
  | .emit, s =>
    Pinned p base l i code initial (sitePC base 72) s ∧
    Emitting l i d code (ramView p initial) (ramView p s)
  | .leave, s =>
    Pinned p base l i code initial (sitePC base 76) s ∧
    Outcome l i peers d code (ramView p initial) (ramView p s) (reference i)
  | .done, s =>
    Returned initial s ∧ Outcome l i peers d code (ramView p initial) (ramView p s) (reference i) ∧
    ∀ q, code q → (ramView p s).read8 q = (ramView p initial).read8 q

end Discv5.LookupAdvance.RISCV64
