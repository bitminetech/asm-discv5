import Proofs.Discv5RequestMessageX86_64Run

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 14000

private theorem iteration_public {s t : Cpu} (pub : SamePublic s t) (n : Nat)
    (lists : distances s = distances t) (inside : n < distanceCount s) :
    distanceIterationTrace s n = distanceIterationTrace t n := by
  have count : distanceCount s = distanceCount t := by
    simpa only [distance_list_len] using congrArg List.length lists
  have val : distanceWord s n = distanceWord t n := by
    rw [← distance_list_index s n inside, ← distance_list_index t n (count ▸ inside)]
    simp only [lists]
  simp only [distanceIterationTrace, encodedDistances, distanceAddress, source, callEvent, spillAddress,
    pub.rip, pub.sp, pub.request, pub.scratch, lists, val]

private theorem distance_public {s t : Cpu} (pub : SamePublic s t) (start count : Nat)
    (lists : distances s = distances t) (inside : start + count ≤ distanceCount s) :
    distanceTrace s start count = distanceTrace t start count := by
  induction count generalizing start with
  | zero => simp only [distanceTrace, distanceGuardTrace, pub.rip, pub.request]
  | succ count ih =>
    simp only [distanceTrace, distanceGuardTrace, pub.rip, pub.request,
      iteration_public pub start lists (by omega),
      ih (start + 1) (by omega)]

theorem trace_public {s t : Cpu} (pub : SamePublic s t) : fullTrace s = fullTrace t := by
  have size : payloadLength s = payloadLength t := by
    unfold payloadLength
    by_cases ping : requestType s = 1#8
    · rw [if_pos ping, if_pos (pub.kind ▸ ping), (pub.ping ping).2]
    · rw [if_neg ping, if_neg (pub.kind ▸ ping), pub.findnode ping]
  have encoded : encodeTrace s = encodeTrace t := by
    unfold encodeTrace
    by_cases ping : requestType s = 1#8
    · rw [if_pos ping, if_pos (pub.kind ▸ ping)]
      have ⟨ptr, seq⟩ := pub.ping ping
      simp only [pingCanonical, pingTrace, prefixEnd, source, callEvent, spillAddress,
        ptr, seq, pub.rip, pub.sp, pub.scratch]
    · rw [if_neg ping, if_neg (pub.kind ▸ ping)]
      have lists := pub.findnode ping
      have sameCount : distanceCount s = distanceCount t := by
        simpa only [distance_list_len] using congrArg List.length lists
      have loop := distance_public pub 0 (distanceCount s) lists (by simp)
      unfold findnodeTrace
      rw [loop]
      simp only [sameCount, prefixEnd, source, pub.rip, pub.scratch]
  have final : finishTraceState s = finishTraceState t := by
    simp only [finishTraceState, source, spillAddress, pub.rip, pub.sp, pub.scratch, size]
  have header : headerTraceState s = headerTraceState t := by
    unfold headerTraceState
    rw [final]
  simp only [fullTrace, prepareTrace, prologueTrace, prologueEvent, storeTrace, dispatchTrace, restoreTrace,
    finishCanonical, callEvent, spillAddress, source, pub.rip, pub.sp, pub.scratch, pub.request, encoded, final, header]

theorem bytes_public {s t : Cpu} (pub : SamePublic s t) (id : requestIdValue s = requestIdValue t) :
    resultBytes s = resultBytes t := by
  simp only [resultBytes, reference, message, id]
  by_cases ping : requestType s = 1#8
  · have seq := (pub.ping ping).2
    rw [if_pos (show requestType s = (1 : BitVec 8) from ping),
      if_pos (show requestType t = (1 : BitVec 8) from pub.kind ▸ ping), seq]
  · have ds := pub.findnode ping
    rw [if_neg (show requestType s ≠ (1 : BitVec 8) from ping),
      if_neg (show requestType t ≠ (1 : BitVec 8) from pub.kind ▸ ping), ds]

end Discv5.RequestMessage.X86_64
