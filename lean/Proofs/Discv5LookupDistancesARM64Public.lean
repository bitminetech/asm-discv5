import Proofs.Discv5LookupDistancesARM64Safety

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace slot offset_in read64_same)

theorem public_ids {s t : State} (shared : SamePublic s t) : targetValue s = targetValue t ∧ remoteValue s = remoteValue t := by
  obtain ⟨_, _, _, _, _, words⟩ := shared
  constructor
  · unfold targetValue Discv5.LogDistance.ARM64.readNodeId
    rw [(words 0 (by decide)).1, (words 1 (by decide)).1, (words 2 (by decide)).1, (words 3 (by decide)).1]
  · unfold remoteValue Discv5.LogDistance.ARM64.readNodeId
    rw [(words 0 (by decide)).2, (words 1 (by decide)).2, (words 2 (by decide)).2, (words 3 (by decide)).2]

private theorem public_entered {s t : State} (a : Entry s) (b : Entry t) (shared : SamePublic s t) :
    Discv5.LogDistance.ARM64.SamePublic (entered s) (entered t) := by
  obtain ⟨pc, stackEq, _, left, right, words⟩ := shared
  refine ⟨congrArg calleeAddress pc, left, right, stackEq, congrArg resume pc, ?_⟩
  intro i hi
  change Discv5.LogDistance.ARM64.idWord (entered s).mem (targetId s).base i =
      Discv5.LogDistance.ARM64.idWord (entered t).mem (targetId t).base i ∧
    Discv5.LogDistance.ARM64.idWord (entered s).mem (remoteId s).base i =
      Discv5.LogDistance.ARM64.idWord (entered t).mem (remoteId t).base i
  rw [target_word a i hi, target_word b i hi, remote_word a i hi, remote_word b i hi]
  exact words i hi

theorem public_trace (callee : Discv5.LogDistance.ARM64.EqualStatement)
    {s u t v : State} {x y : List Access} (initial : Entry s) (peer : Entry u) (shared : SamePublic s u)
    (a : Execution s t x) (b : Execution u v y) : x = y := by
  obtain ⟨childA, logA, pathA, ranA, mathA, traceA⟩ := a.decomposition
  obtain ⟨childB, logB, pathB, ranB, mathB, traceB⟩ := b.decomposition
  have call : logA = logB := callee.publicTrace _ _ _ _ _ _ (callee_entry initial) (callee_entry peer)
    (public_entered initial peer shared) ranA ranB
  obtain ⟨id1, id2⟩ := public_ids shared
  have commonDistance : distance s = distance u := by simp only [distance, id1, id2]
  rw [commonDistance, mathB] at mathA
  have path := (Option.some.inj mathA).symm
  rw [traceA, traceB, call, path]
  simp only [fullTrace, initialTrace, setupTrace, saveTrace, scalarTrace, restoreTrace, restoreEvent, returnTrace, slot,
    shared.1, shared.2.1]

theorem public_output {s u t v : State} {x y : List Access} (shared : SamePublic s u)
    (a : Execution s t x) (b : Execution u v y) : output t = output v := by
  obtain ⟨id1, id2⟩ := public_ids shared
  rw [a.result, b.result, id1, id2]

theorem peer_public {s : State} {other : Memory} (entry : Entry s) (stable : StableLoan s other) :
    SamePublic s {s with mem := other} := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  change Discv5.LogDistance.ARM64.idWord s.mem (targetId s).base i =
      Discv5.LogDistance.ARM64.idWord other (targetId s).base i ∧
    Discv5.LogDistance.ARM64.idWord s.mem (remoteId s).base i =
      Discv5.LogDistance.ARM64.idWord other (remoteId s).base i
  constructor <;> unfold Discv5.LogDistance.ARM64.idWord <;> apply congrArg rev64 <;> apply read64_same <;> intro j hj
  · apply Eq.symm
    apply stable
    right; right; left
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.targetIdValid (by change 8 * i + j < 32; omega)
  · apply Eq.symm
    apply stable
    right; right; right; left
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.remoteIdValid (by change 8 * i + j < 32; omega)

end Discv5.LookupDistances.ARM64
