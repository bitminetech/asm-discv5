import Proofs.Discv5RequestMessageRISCV64Facts

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

private theorem same_source {p : Placement} {a b : Machine} (same : SamePublic p a b) :
    source a = source b := congrArg (fun addr => addr + BitVec.ofNat 64 MsgFinish.payloadOffset) same.scratch

private theorem same_count {p : Placement} {a b : Machine} (same : SamePublic p a b) (nonPing : requestType p a ≠ 1#8) :
    distanceCount p a = distanceCount p b := by
  rw [← distance_list_length p a, ← distance_list_length p b, (same.distances nonPing)]

private theorem same_word {p : Placement} {a b : Machine} (same : SamePublic p a b)
    (nonPing : requestType p a ≠ 1#8) (n : Nat) (inside : n < distanceCount p a) : distanceWord p a n = distanceWord p b n := by
  have left : n < (distances p a).length := by simpa only [distance_list_length] using inside
  have right : n < (distances p b).length := by rw [← (same.distances nonPing)]; exact left
  have indexL : (distances p a)[n] = distanceWord p a n := by simp [distances]
  have indexR : (distances p b)[n] = distanceWord p b n := by simp [distances]
  have equal : (distances p a)[n] = (distances p b)[n] := by
    exact List.getElem_of_eq (same.distances nonPing) left
  exact indexL.symm.trans (equal.trans indexR)

private theorem same_length {p : Placement} {a b : Machine} (same : SamePublic p a b) :
    (referencePayload p a).length = (referencePayload p b).length := by
  by_cases ping : requestType p a = 1#8
  · have kindA : requestType p a = (1 : BitVec 8) := ping
    have kindB : requestType p b = (1 : BitVec 8) := same.kind.symm.trans kindA
    simp only [referencePayload, payload, if_pos kindA, if_pos kindB, same.sequence, List.length_append]
    change (idBytes p a).length + _ = (idBytes p b).length + _
    rw [idBytes_length, idBytes_length]
  · have kindA : requestType p a ≠ (1 : BitVec 8) := ping
    have kindB : requestType p b ≠ (1 : BitVec 8) := fun h => kindA (same.kind.trans h)
    simp only [referencePayload, payload, if_neg kindA, if_neg kindB, same.distances ping, List.length_append]
    change (idBytes p a).length + _ = (idBytes p b).length + _
    rw [idBytes_length, idBytes_length]

private theorem same_distance_loop {p : Placement} {a b : Machine} {base : Address} (same : SamePublic p a b)
    (nonPing : requestType p a ≠ 1#8) (n fuel : Nat) (valid : n + fuel = distanceCount p a) :
    distanceLoopTrace p a base n fuel = distanceLoopTrace p b base n fuel := by
  induction fuel generalizing n with
  | zero => simp only [distanceLoopTrace, distanceConditionTrace, same.request]
  | succ fuel ih =>
    have encoded : distanceBodySoFar p a n = distanceBodySoFar p b n := by
      simp only [distanceBodySoFar, (same.distances nonPing)]
    have cursor : nextDistance p a n = nextDistance p b n := by
      simp only [nextDistance, same_source same, encoded]
    have word := same_word same nonPing n (by omega)
    rw [distanceLoopTrace, distanceLoopTrace]
    simp only [distanceConditionTrace, distanceRoundTrace, distanceScalarTrace, distanceArgsTrace, distanceAddress,
      same.request, cursor, word, ih (n + 1) (by omega)]

private theorem same_local {p : Placement} {a b : Machine} {base : Address} (same : SamePublic p a b) :
    localPayloadTrace p a base = localPayloadTrace p b base := by
  by_cases ping : requestType p a = 1#8
  · have pingB : requestType p b = 1#8 := same.kind.symm.trans ping
    simp only [localPayloadTrace, ping, pingB, if_true, dispatchTrace, pingArgumentsTrace, same_source same,
      same.request, same.scratch, same.context, same.sequence]
  · have pingB : requestType p b ≠ 1#8 := fun h => ping (same.kind.trans h)
    have count := same_count same ping
    have loop := same_distance_loop (base := base) same ping 0 (distanceCount p a) (Nat.zero_add _)
    rw [count] at loop
    simp only [localPayloadTrace, ping, pingB, if_false, dispatchTrace, same_source same, same.request, count, loop]

private theorem same_slot {p : Placement} {a b : Machine} (same : SamePublic p a b) (i : Nat) :
    spillSlot a i = spillSlot b i := by
  change stackPointer a - 112#64 + BitVec.ofNat 64 (8 * i) =
    stackPointer b - 112#64 + BitVec.ofNat 64 (8 * i)
  rw [same.stack]

private theorem same_spills {p : Placement} {a b : Machine} {base : Address} (same : SamePublic p a b)
    (n : Nat) (fit : n ≤ 13) : spillsTrace a base n fit = spillsTrace b base n fit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [spillsTrace, same_slot same n, ih (by omega)]

private theorem same_head {p : Placement} {a b : Machine} {base : Address} (same : SamePublic p a b) :
    headTrace p a base = headTrace p b base := by
  simp only [headTrace, prefixTrace, same_spills same, same_source same, same.request, same_local same]

private theorem same_exit {p : Placement} {a b : Machine} {base : Address} (same : SamePublic p a b) :
    exitTrace a base = exitTrace b base := by simp only [exitTrace, restoreTrace, same_slot same]

theorem serialization_public_trace {p : Placement} {a b : Machine} {base : Address}
    (finish : Equal MsgFinish.RISCV64.requirements) (same : SamePublic p a b)
    {left right : List Access} (first : SerializationTrace p a base left)
    (second : SerializationTrace p b base right) : left = right := by
  obtain ⟨x, y, one, ox, rx, ax, rfl⟩ := first.observed
  obtain ⟨u, v, two, ou, ru, bu, rfl⟩ := second.observed
  have agree : MsgFinish.RISCV64.PublicEq x u := by
    refine ⟨?_, ax.scratch.trans (same.scratch.trans bu.scratch.symm),
      ax.continuation.trans bu.continuation.symm, ?_⟩
    · rw [ax.stack, bu.stack]
      change stackPointer a - 112#64 = stackPointer b - 112#64
      rw [same.stack]
    · rw [ax.length, bu.length, same_length same]
  have within := finish.publicTrace p (finishTarget base) x u y v one two ox ou agree rx ru
  rw [same_head same, same_exit same, within]

theorem fetched_public_trace {p : Placement} {a b af bf : Machine} {base : Address} {left right : List Access}
    (ea : Entry p a base) (eb : Entry p b base)
    (store : Equal StoreBE.RISCV64.requirements) (uint : Equal RLPUInt.RISCV64.requirements)
    (finish : Equal MsgFinish.RISCV64.requirements)
    (same : SamePublic p a b) (ra : Completed base a af left) (rb : Completed base b bf right) :
    left = right := by
  obtain ⟨_, ta, _, replayA, returnA, _, _, _, _, _, _, observesA⟩ := bounded_ethlib_run ea store uint finish
  obtain ⟨_, tb, _, replayB, returnB, _, _, _, _, _, _, observesB⟩ := bounded_ethlib_run eb store uint finish
  have leftEq := (ra.1.end_unique ea ra.2 replayA returnA).2
  have rightEq := (rb.1.end_unique eb rb.2 replayB returnB).2
  exact leftEq.trans ((serialization_public_trace finish same observesA observesB).trans rightEq.symm)

end Discv5.RequestMessage.RISCV64
