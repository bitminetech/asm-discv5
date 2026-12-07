import Proofs.Discv5EmitDoneARM64Shape

namespace Discv5.EmitDone.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

theorem action_public {actual : Nat} {s u : State} (left : Entry actual s) (right : Entry actual u)
    (pub : SamePublic s u) :
    Discv5.Action.ARM64.SamePublic (actionEntryState s) (actionEntryState u) := by
  obtain ⟨pc, sp, _, _, scratch, buffer, capacity, used⟩ := pub
  obtain ⟨ascratch, abuffer, acapacity, aused⟩ := action_reads left
  obtain ⟨bscratch, bbuffer, bcapacity, bused⟩ := action_reads right
  exact ⟨congrArg actionPC pc, congrArg (· - 96#64) sp, congrArg actionResume pc,
    ascratch.trans (scratch.trans bscratch.symm), abuffer.trans (buffer.trans bbuffer.symm),
    acapacity.trans (capacity.trans bcapacity.symm), aused.trans (used.trans bused.symm), rfl⟩

theorem output_public {s u : State} (pub : SamePublic s u) : (actionBytes s).base = (actionBytes u).base := by
  obtain ⟨_, _, _, _, _, buffer, _, used⟩ := pub
  change Discv5.Action.ARM64.output s = Discv5.Action.ARM64.output u
  unfold Discv5.Action.ARM64.output
  rw [buffer, used]

theorem fits_public {s u : State} (pub : SamePublic s u) : Fits s ↔ Fits u := by
  obtain ⟨_, _, _, _, _, _, capacity, used⟩ := pub
  unfold Fits
  rw [capacity, used]

theorem enter_public {s u : State} (pub : SamePublic s u) : enterTrace s = enterTrace u := by
  obtain ⟨pc, sp, _⟩ := pub
  simp only [enterTrace, Discv5.Bucket.ARM64.setupTrace, Discv5.Bucket.ARM64.saveTrace,
    Discv5.Bucket.ARM64.stack, List.map_cons, List.map_nil, plain, pc, sp]

theorem finish_public {s u : State} (pub : SamePublic s u) : finishTrace s = finishTrace u := by
  obtain ⟨pc, sp, _⟩ := pub
  simp only [finishTrace, restoreTrace, restoreEvent, stack, pc, sp]

theorem payload_public {s u v w : State} (pub : SamePublic s u)
    (out₁ : v.readReg64 .x0 = (actionBytes s).base) (out₂ : w.readReg64 .x0 = (actionBytes u).base) :
    payloadTrace s v = payloadTrace u w := by
  have same := output_public pub
  obtain ⟨pc, _⟩ := pub
  simp only [payloadTrace, storeEvent, plain, pc, out₁, out₂, same]

theorem copy_public {s u v w : State} (pub : SamePublic s u)
    (out₁ : v.readReg64 .x0 = (actionBytes s).base) (out₂ : w.readReg64 .x0 = (actionBytes u).base)
    (src₁ : v.readReg64 (.gpr 19) = (input s).base) (src₂ : w.readReg64 (.gpr 19) = (input u).base)
    (sp₁ : v.sp = (stack s).base) (sp₂ : w.sp = (stack u).base) :
    Discv5.Copy.ARM64.PublicEq (copyEntryState s v) (copyEntryState u w) := by
  have same := output_public pub
  obtain ⟨pc, sp, _, src, _⟩ := pub
  exact ⟨congrArg copyPC pc, (payload_dest out₁).trans ((congrArg (· + 16#64) same).trans (payload_dest out₂).symm),
    src₁.trans (src.trans src₂.symm), rfl, sp₁.trans ((congrArg (· - 96#64) sp).trans sp₂.symm), congrArg copyResume pc⟩

theorem public_trace (action : CheckedAction) (copy : CheckedCopy) : requirements.publicTrace := by
  intro actual s u t v trace other left right pub run otherRun
  obtain ⟨pre, post, ⟨a, acted⟩, branch⟩ := complete_shape action copy left run
  obtain ⟨pre', post', ⟨b, acted'⟩, branch'⟩ := complete_shape action copy right otherRun
  have actionEq := action.publicTrace actual (actionEntryState s) (actionEntryState u) a b trace.action other.action
    (action_caller left) (action_caller right) (action_public left right pub) acted acted'
  have body : trace.payload = other.payload ∧ trace.copy = other.copy := by
    by_cases fits : Fits s
    · rw [if_pos fits] at branch
      rw [if_pos ((fits_public pub).mp fits)] at branch'
      obtain ⟨m, x, h, out, src, sp, _, valid, copied⟩ := branch
      obtain ⟨n, y, h', out', src', sp', _, valid', copied'⟩ := branch'
      have eq := copy.publicTrace (copyEntryState s m) (copyEntryState u n) x y trace.copy other.copy valid valid'
        (copy_public pub out out' src src' sp sp') copied copied'
      exact ⟨h.trans ((payload_public pub out out').trans h'.symm), eq.1⟩
    · rw [if_neg fits] at branch
      rw [if_neg (fun h => fits ((fits_public pub).mpr h))] at branch'
      exact ⟨branch.1.trans (by rw [branch'.1]; unfold plain; rw [pub.1]), branch.2.trans branch'.2.symm⟩
  cases trace
  cases other
  congr
  all_goals first
    | exact pre.trans ((enter_public pub).trans pre'.symm)
    | exact actionEq
    | exact body.1
    | exact body.2
    | exact post.trans ((finish_public pub).trans post'.symm)

end Discv5.EmitDone.ARM64
