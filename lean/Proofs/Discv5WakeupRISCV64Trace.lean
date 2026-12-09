import Proofs.Discv5WakeupRISCV64ABI
import Proofs.Discv5WakeupRISCV64PublicInputs
import Proofs.Discv5WakeupRISCV64ComputePublic

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stack stackPointer)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Public addresses, buffer occupancy, refresh presence and request activity.
Deadline values themselves are intentionally absent. -/
structure SamePublic (p q : Placement) (s t : Machine) : Prop where
  sp : stackPointer s = stackPointer t
  link : link s = link t
  scratch : scratch s = scratch t
  state : statePointer p s = statePointer q t
  buffer : Discv5.Action.RISCV64.buffer p s = Discv5.Action.RISCV64.buffer q t
  capacity : Discv5.Action.RISCV64.capacity p s = Discv5.Action.RISCV64.capacity q t
  used : Discv5.Action.RISCV64.used p s = Discv5.Action.RISCV64.used q t
  refresh : refreshAt p s (statePointer p s) = 0#64 ↔ refreshAt q t (statePointer q t) = 0#64
  activity : ∀ i < 32,
    (markerAt p s (statePointer p s + 233136#64 + BitVec.ofNat 64 (152 * i)) = 0#8 ↔
     markerAt q t (statePointer q t + 233136#64 + BitVec.ofNat 64 (152 * i)) = 0#8)

theorem call_same_public {p q : Placement} {s t a b : Machine} {base : Address}
    (common : SamePublic p q s t) (one : CallInputs p s a base) (two : CallInputs q t b base) :
    Discv5.Action.RISCV64.SamePublic p q a b := by
  refine ⟨?_, one.link.trans two.link.symm, ?_, ?_, ?_, ?_, one.size.trans two.size.symm⟩
  · rw [one.sp, two.sp]
    simp only [stack, common.sp]
  · rw [one.scratchField, two.scratchField]
    change scratch s + 16#64 = scratch t + 16#64
    rw [common.scratch]
  · exact one.buffer.trans (common.buffer.trans two.buffer.symm)
  · exact one.capacity.trans (common.capacity.trans two.capacity.symm)
  · exact one.used.trans (common.used.trans two.used.symm)

theorem compute_same_public {p q : Placement} {s t : Machine} {base : Address}
    (one : FrameEntry p s base) (two : FrameEntry q t base)
    (v : SavedValues s) (w : SavedValues t) (common : SamePublic p q s t) :
    computeTrace p (preparedState p base s v) base (scratch s) (statePointer p s) =
      computeTrace q (preparedState q base t w) base (scratch t) (statePointer q t) := by
  rw [compute_trace_prepared one v, compute_trace_prepared two w]
  rw [← common.scratch, ← common.state]
  apply compute_trace_public
  · simpa [← common.state] using common.refresh
  · simpa [← common.state] using common.activity

/-- Publicly indistinguishable inputs yield identical full wrapper and nested
Action transcripts, irrespective of deadline order. -/
theorem public_trace {p q : Placement} {actual otherActual : Nat} {s t u v : Machine} {base : Address}
    {trace other : Transcript} (one : FrameEntry p s base) (oneData : CallEntryData p actual s base)
    (two : FrameEntry q t base) (twoData : CallEntryData q otherActual t base)
    (common : SamePublic p q s t) (leftCompleted : Completed base s u trace)
    (rightCompleted : Completed base t v other) : trace = other := by
  obtain ⟨sv⟩ := saved_values oneData
  obtain ⟨tv⟩ := saved_values twoData
  have salign := target_even oneData
  have talign := target_even twoData
  obtain ⟨a, b, ac, left, result, body, leading, frame, sp, ra, arg, kind, size, memory,
    callee, action, actionResult, outReg, trailing, bodyEq, finalFrame, finalPC, finalRA, finalResult,
    savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ := run one oneData sv salign
  obtain ⟨c, d, bc, right, result', body', leading', frame', sp', ra', arg', kind', size', memory',
    callee', action', actionResult', outReg', trailing', bodyEq', finalFrame', finalPC', finalRA', finalResult',
    savedMinimum', savedState', savedScratch', finalSP', zeroMem', patchMem'⟩ := run two twoData tv talign
  have inOne := call_inputs one oneData sv sp arg size ra memory
  have inTwo := call_inputs two twoData tv sp' arg' size' ra' memory'
  have contract := RISCV64.discv5_action.equal
  have ⟨sameAction, sameOut⟩ := contract.disclosure p q actual otherActual a c (target base) b d ac bc
    callee callee' (call_same_public common inOne inTwo) action action'
  have resultEq : result = result' := Option.some.inj (outReg.symm.trans (sameOut.trans outReg'))
  have stackEq : stack s = stack t := by simp only [stack, common.sp]
  have prologueEq : prologueTrace base s = prologueTrace base t := by
    simp only [prologueTrace, Saved.address, stackEq]
  have restoreEq : restoreTrace base s = restoreTrace base t := by
    simp only [restoreTrace, Saved.address, stackEq]
  have computeEq := compute_same_public one two sv tv common
  let lt := prologueTrace base s ++ [event base 5] ++
    computeTrace p (preparedState p base s sv) base (scratch s) (statePointer p s) ++
      [event base 30, event base 31, event base 32, event base 33]
  let rt := prologueTrace base t ++ [event base 5] ++
    computeTrace q (preparedState q base t tv) base (scratch t) (statePointer q t) ++
      [event base 30, event base 31, event base 32, event base 33]
  have leftRun : Completed base s left ⟨lt, ac, body⟩ := .returned leading callee.pc action trailing finalPC
  have rightRun : Completed base t right ⟨rt, bc, body'⟩ := .returned leading' callee'.pc action' trailing' finalPC'
  obtain ⟨_, _, _, uniqueLeft⟩ := completed_unique one oneData sv salign
  obtain ⟨_, _, _, uniqueRight⟩ := completed_unique two twoData tv talign
  obtain ⟨_, traceEq⟩ := uniqueLeft u trace leftCompleted
  obtain ⟨_, traceRunEq⟩ := uniqueLeft left _ leftRun
  obtain ⟨_, otherEq⟩ := uniqueRight v other rightCompleted
  obtain ⟨_, otherRunEq⟩ := uniqueRight right _ rightRun
  rw [← traceRunEq] at traceEq
  rw [← otherRunEq] at otherEq
  rw [traceEq, otherEq]
  simp only [lt, rt, prologueEq, computeEq, sameAction, bodyEq, bodyEq', resultEq, restoreEq]

end Discv5.Wakeup.RISCV64
