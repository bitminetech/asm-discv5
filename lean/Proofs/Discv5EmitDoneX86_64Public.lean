import Proofs.Discv5EmitDoneX86_64Shape

namespace Discv5.EmitDone.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

theorem action_public {g : Grants} {actual : Nat} {s u : Cpu} (left : Entry g actual s) (right : Entry g actual u)
    (pub : SamePublic s u) :
    Discv5.Action.X86_64.SamePublic (actionEntryState s) (actionEntryState u) := by
  obtain ⟨pc, sp, _, _, scratch, buffer, capacity, used⟩ := pub
  obtain ⟨ascratch, abuffer, acapacity, aused⟩ := decoded_entry left
  obtain ⟨bscratch, bbuffer, bcapacity, bused⟩ := decoded_entry right
  exact ⟨congrArg actionPC pc, congrArg (· - 64#64) sp, (action_continuation s).trans ((congrArg actionResume pc).trans (action_continuation u).symm),
    ascratch.trans (scratch.trans bscratch.symm), abuffer.trans (buffer.trans bbuffer.symm),
    acapacity.trans (capacity.trans bcapacity.symm), aused.trans (used.trans bused.symm), rfl⟩

theorem output_public {s u : Cpu} (pub : SamePublic s u) : (actionBytes s).base = (actionBytes u).base := by
  obtain ⟨_, _, _, _, _, buffer, _, used⟩ := pub
  change Discv5.Action.X86_64.output s = Discv5.Action.X86_64.output u
  unfold Discv5.Action.X86_64.output
  rw [buffer, used]

theorem fits_public {s u : Cpu} (pub : SamePublic s u) : Fits s ↔ Fits u := by
  obtain ⟨_, _, _, _, _, _, capacity, used⟩ := pub
  unfold Fits
  rw [capacity, used]

theorem enter_public {s u : Cpu} (pub : SamePublic s u) : enterTrace s = enterTrace u := by
  obtain ⟨pc, sp, _⟩ := pub
  simp only [enterTrace, spillTrace, spillEvent, plain, writeAccess, sitePC,
    Discv5.Bucket.X86_64.spillAddress, pc, sp]

theorem finish_public {s u : Cpu} (pub : SamePublic s u) : returnTrace s = returnTrace u := by
  obtain ⟨pc, sp, _⟩ := pub
  simp only [returnTrace, popTrace, popEvent, plain, readAccess, sitePC,
    Discv5.Bucket.X86_64.spillAddress, pc, sp]

theorem payload_public {s u v w : Cpu} (pub : SamePublic s u)
    (out₁ : v.regs.rax = (actionBytes s).base) (out₂ : w.regs.rax = (actionBytes u).base) :
    payloadTrace s v = payloadTrace u w := by
  have same := output_public pub
  have pc := pub.1
  simp only [payloadTrace, writeAccess, plain, sitePC, Discv5.Bucket.X86_64.spillAddress, pc, pub.2.1, out₁, out₂, same]

theorem copy_public {s u v w : Cpu} (pub : SamePublic s u)
    (out₁ : v.regs.rax = (actionBytes s).base) (out₂ : w.regs.rax = (actionBytes u).base)
    (src₁ : v.regs.rbx = (input s).base) (src₂ : w.regs.rbx = (input u).base)
    :
    Discv5.Copy.X86_64.PublicEq (copyEntryState s v) (copyEntryState u w) := by
  have same := output_public pub
  obtain ⟨pc, sp, _, src, _⟩ := pub
  exact ⟨congrArg copyPC pc, (copy_dest out₁).trans ((congrArg (· + 16#64) same).trans (copy_dest out₂).symm),
    src₁.trans (src.trans src₂.symm), rfl, congrArg (· - 64#64) sp,
    (copy_continuation s v).trans ((congrArg copyResume pc).trans (copy_continuation u w).symm)⟩

theorem public_trace (action : CheckedAction) (copy : CheckedCopy) : requirements.publicTrace := by
  intro g actual s u t v trace other left right pub run otherRun
  obtain ⟨pre, post, ⟨a, acted⟩, branch⟩ := shape action copy left run
  obtain ⟨pre', post', ⟨b, acted'⟩, branch'⟩ := shape action copy right otherRun
  have actionEq := action.publicTrace g g actual actual (actionEntryState s) (actionEntryState u) a b trace.action other.action
    (action_entry left) (action_entry right) (action_public left right pub) acted acted'
  have body : trace.payload = other.payload ∧ trace.copy = other.copy := by
    by_cases fits : Fits s
    · rw [if_pos fits] at branch
      rw [if_pos ((fits_public pub).mp fits)] at branch'
      obtain ⟨m, x, h, out, src, valid, copied⟩ := branch
      obtain ⟨n, y, h', out', src', valid', copied'⟩ := branch'
      have eq := copy.publicTrace (copyGrants g) (copyGrants g) (copyEntryState s m) (copyEntryState u n) x y trace.copy other.copy valid valid'
        (copy_public pub out out' src src') copied copied'
      exact ⟨h.trans ((payload_public pub out out').trans h'.symm), eq.1⟩
    · rw [if_neg fits] at branch
      rw [if_neg (fun h => fits ((fits_public pub).mpr h))] at branch'
      exact ⟨branch.1.trans (by rw [branch'.1]; simp only [plain, sitePC, pub.1]), branch.2.trans branch'.2.symm⟩
  cases trace
  cases other
  congr
  all_goals first
    | exact pre.trans ((enter_public pub).trans pre'.symm)
    | exact actionEq
    | exact body.1
    | exact body.2
    | exact post.trans ((finish_public pub).trans post'.symm)

end Discv5.EmitDone.X86_64
