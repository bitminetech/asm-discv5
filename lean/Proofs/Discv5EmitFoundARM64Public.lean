import Proofs.Discv5EmitFoundARM64Shape

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

theorem action_public {actual : Nat} {s u : State} (left : Entry actual s) (right : Entry actual u)
    (pub : SamePublic s u) :
    Discv5.Action.ARM64.SamePublic (actionEntryState s) (actionEntryState u) := by
  obtain ⟨pc, sp, _, _, count, _, scratch, buffer, capacity, used⟩ := pub
  obtain ⟨ascratch, abuffer, acapacity, aused⟩ := action_reads left
  obtain ⟨bscratch, bbuffer, bcapacity, bused⟩ := action_reads right
  exact ⟨congrArg actionPC pc, congrArg (· - 96#64) sp, congrArg actionResume pc,
    ascratch.trans (scratch.trans bscratch.symm), abuffer.trans (buffer.trans bbuffer.symm),
    acapacity.trans (capacity.trans bcapacity.symm), aused.trans (used.trans bused.symm), (request_size left).trans ((congrArg length count).trans (request_size right).symm)⟩

theorem output_public {s u : State} (pub : SamePublic s u) : (actionBytes s).base = (actionBytes u).base := by
  obtain ⟨_, _, _, _, _, _, _, buffer, _, used⟩ := pub
  change Discv5.Action.ARM64.output s = Discv5.Action.ARM64.output u
  unfold Discv5.Action.ARM64.output
  rw [buffer, used]

theorem fits_public {s u : State} (pub : SamePublic s u) : Fits s ↔ Fits u := by
  obtain ⟨_, _, _, _, count, _, _, _, capacity, used⟩ := pub
  unfold Fits
  rw [capacity, used, count]

theorem enter_public {s u : State} (pub : SamePublic s u) : enterTrace s = enterTrace u := by
  obtain ⟨pc, sp, _, scratchEq, _⟩ := pub
  simp only [enterTrace, Discv5.Bucket.ARM64.setupTrace, Discv5.Bucket.ARM64.saveTrace,
    Discv5.Bucket.ARM64.stack, plain, pc, sp, lengthField, byteList, scratchEq]

theorem record_public {s u : State} (pub : SamePublic s u) : recordTrace s = recordTrace u := by
  obtain ⟨pc, _, _, scratchEq, _⟩ := pub
  simp only [recordTrace, plain, pc, offsetField, byteList, scratchEq]

theorem finish_public {s u : State} (pub : SamePublic s u) : finishTrace s = finishTrace u := by
  obtain ⟨pc, sp, _⟩ := pub
  simp only [finishTrace, restoreTrace, restoreEvent, stack, pc, sp]

theorem payload_public {s u v w : State} (pub : SamePublic s u)
    (out₁ : v.readReg64 .x0 = (actionBytes s).base) (out₂ : w.readReg64 .x0 = (actionBytes u).base) :
    payloadTrace s v = payloadTrace u w := by
  have same := output_public pub
  obtain ⟨pc, _⟩ := pub
  simp only [payloadTrace, storeEvent, plain, pc, out₁, out₂, same]

theorem copy_public {s u v w : State} {a b : Region} {offset : Nat} {resume : Site}
    (pub : SamePublic s u) (left : CopySpec s v a offset resume) (right : CopySpec u w b offset resume)
    (src : a.base = b.base) (size : a.size = b.size) :
    Discv5.Copy.ARM64.PublicEq v w := by
  have dst := output_public pub
  obtain ⟨pc, sp, _⟩ := pub
  exact ⟨left.start.trans ((congrArg copyPC pc).trans right.start.symm),
    left.dst.trans ((congrArg (· + BitVec.ofNat 64 offset) dst).trans right.dst.symm),
    left.src.trans (src.trans right.src.symm), left.size.trans (size.trans right.size.symm),
    left.sp.trans ((congrArg (· - 96#64) sp).trans right.sp.symm),
    left.link.trans ((congrArg (fun base => Discv5.Action.ARM64.sitePC base resume) pc).trans right.link.symm)⟩

theorem public_trace (action : CheckedAction) (copy : CheckedCopy) : requirements.publicTrace := by
  intro actual s u t v trace other left right pub run otherRun
  obtain ⟨pre, post, ⟨a, acted⟩, branch⟩ := complete_shape action copy left run
  obtain ⟨pre', post', ⟨b, acted'⟩, branch'⟩ := complete_shape action copy right otherRun
  have actionEq := action.publicTrace actual (actionEntryState s) (actionEntryState u) a b trace.action other.action
    (action_caller left) (action_caller right) (action_public left right pub) acted acted'
  have body : trace.payload = other.payload ∧ trace.idCopy = other.idCopy ∧
      trace.recordSetup = other.recordSetup ∧ trace.copy = other.copy := by
    by_cases fits : Fits s
    · have fits' := (fits_public pub).mp fits
      rw [if_pos fits] at branch
      rw [if_pos fits'] at branch'
      obtain ⟨m, w, t, body, recordBatch, id₁, rec₁, idDone, recDone⟩ := branch
      obtain ⟨n, x, v, body', recordBatch', id₂, rec₂, idDone', recDone'⟩ := branch'
      have left1 := call_copy_entry left id₁.boundary fits id₁.spec
      have right1 := call_copy_entry right id₂.boundary fits' id₂.spec
      have left2 := call_copy_entry left rec₁.boundary fits rec₁.spec
      have right2 := call_copy_entry right rec₂.boundary fits' rec₂.spec
      have publicId : (idLoan s).base = (idLoan u).base := by
        obtain ⟨_, _, _, same, _⟩ := pub
        simp only [idLoan, same]
      have publicRecord : (input s).base = (input u).base := by
        obtain ⟨_, _, _, same, _, offset, _⟩ := pub
        simp only [input, byteList, same, offset]
      have publicSize : (input s).size = (input u).size := by
        obtain ⟨_, _, _, _, same, _⟩ := pub
        exact same
      have idEq := (copy.publicTrace _ _ w x _ _ left1 right1
        (copy_public pub id₁.spec id₂.spec publicId rfl) idDone idDone').1
      have recEq := (copy.publicTrace _ _ t v _ _ left2 right2
        (copy_public pub rec₁.spec rec₂.spec publicRecord publicSize) recDone recDone').1
      exact ⟨body.trans ((payload_public pub id₁.output id₂.output).trans body'.symm),
        idEq, recordBatch.trans ((record_public pub).trans recordBatch'.symm), recEq⟩
    · rw [if_neg fits] at branch
      rw [if_neg (fun h => fits ((fits_public pub).mpr h))] at branch'
      exact ⟨branch.1.trans (by rw [branch'.1]; unfold plain; rw [pub.1]),
        branch.2.1.trans branch'.2.1.symm, branch.2.2.1.trans branch'.2.2.1.symm,
        branch.2.2.2.trans branch'.2.2.2.symm⟩
  cases trace
  cases other
  congr
  all_goals first
    | exact pre.trans ((enter_public pub).trans pre'.symm)
    | exact actionEq
    | exact body.1
    | exact body.2.1
    | exact body.2.2.1
    | exact body.2.2.2
    | exact post.trans ((finish_public pub).trans post'.symm)

end Discv5.EmitFound.ARM64
