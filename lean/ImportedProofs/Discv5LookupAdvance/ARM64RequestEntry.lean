import ImportedProofs.Discv5LookupAdvance.ARM64Host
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

variable {u : State} {io : SendMessage.Input} {args : RequestStart.Args}
variable {c : RequestStart.ARM64.Driver l io args (loan l code) u}

theorem request_entry (o : Start l i peers d code initial)
    (call : Handoff l code s u (childPC initial.pc .request_start) (sitePC initial.pc 56))
    (arg : StartInput l i j cand u)
    (argsEq : args = parameters l i j cand)
    (ioEq : io = selectedInput l i peers initial.mem d progress j)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers initial.mem d code progress j.val u.mem)
    (host : RequestStart.ARM64.LookupHost c) :
    RequestStart.ARM64.Boundary c := by
  subst args io
  apply host.boundary
  obtain ⟨whereSP,low,alignment⟩ := call.bounds o
  have frame : (stack u).base = l.sp := by
    exact congrArg Region.base (call.distance_stack o)
  have member : ∀ q, (stack u).Contains q → (childFrame l).Contains q := by
    intro q hit
    change (LookupDistances.ARM64.stack u).Contains q at hit
    rw [call.distance_stack o] at hit
    exact hit
  have apart : (stack u).Disjoint (RequestStart.ARM64.callerCode u) := by
    intro q memberQ hit
    exact (loan_region o.space (host.image q hit)).2 (child_nested o.space (member q memberQ))
  have ready : RequestStart.ARM64.SaveEntry u := {
    running := call.live
    callerImage := host.callerImage
    callerCodeValid := host.callerCodeValid
    stackLower := low
    stackAligned := alignment
    stackWrite := host.stackWrite
    stackSeparate := apart
    continuationSeparate := host.continuationSeparate }
  exact {
    entry := ready
    arch := o.arch
    sp := frame
    work := arg.first
    peer := arg.second
    kind := arg.third
    count := arg.fourth
    dist := arg.fifth
    image := host.image
    data := (data.select here).2
    read := host.read }

end Discv5.LookupAdvance.ARM64
