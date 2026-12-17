import ImportedProofs.Discv5LookupAdvance.ARM64Mapping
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

theorem distance_entry {u : State} (o : Start l i peers d code initial)
    (call : Handoff l code s u (childPC initial.pc .lookup_distances) (sitePC initial.pc 49))
    (arg : DistanceInput l i j u) (map : DistanceMapping u code) :
    LookupDistances.ARM64.Entry u := by
  obtain ⟨whereSP,low,alignment⟩ := call.bounds o
  obtain ⟨left,right,addresses⟩ := arg.areas o.space.valid
  have stackEq := call.distance_stack o
  have noText : ∀ q, code q → ¬ (LookupDistances.ARM64.stack u).Contains q := by
    rw [stackEq]
    exact fun q inCode hit => (loan_region o.space (.inl inCode)).2 (child_nested o.space hit)
  have noData : ∀ q, (LookupDistances.ARM64.stack u).Contains q →
      ¬ ((LookupDistances.ARM64.targetId u).Contains q ∨ (LookupDistances.ARM64.remoteId u).Contains q) := by
    rw [stackEq]
    exact fun q hit data => child_apart o.space hit (addresses q data)
  have apart : ∀ q, (LookupDistances.ARM64.stack u).Contains q →
      ¬ (LookupDistances.ARM64.callerCode u).Contains q ∧ ¬ (LookupDistances.ARM64.calleeCode u).Contains q ∧
      ¬ (LookupDistances.ARM64.targetId u).Contains q ∧ ¬ (LookupDistances.ARM64.remoteId u).Contains q := by
    intro q hit
    exact ⟨fun bad => noText q (map.bodyText q bad) hit,fun bad => noText q (map.logText q bad) hit,
      fun bad => noData q hit (.inl bad),fun bad => noData q hit (.inr bad)⟩
  exact {
    running := call.live
    callerImage := map.callerImage
    calleeImage := map.calleeImage
    callerCodeValid := map.callerCodeValid
    calleeCodeValid := map.calleeCodeValid
    calleeBelow := map.calleeBelow
    separateCode := map.separateCode
    stackLower := low
    stackAligned := alignment
    stackRead := map.stackRead
    stackWrite := map.stackWrite
    targetIdValid := left
    remoteIdValid := right
    targetIdRead := map.targetIdRead
    remoteIdRead := map.remoteIdRead
    stackSeparate := apart
    continuationAligned := map.continuationAligned
    continuationExec := map.continuationExec
    continuationOutsideStack := fun k hk => noText _ (map.backText k hk)
    continuationSeparate := map.continuationSeparate }

end Discv5.LookupAdvance.ARM64
