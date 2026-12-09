import Proofs.Discv5WakeupRISCV64Deterministic

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

theorem scan_length (p : Placement) (s : Machine) (base pointer : Address) (n : Nat) :
    (scanTrace p s base pointer n).length ≤ 11 * n := by
  induction n generalizing pointer with
  | zero => simp [scanTrace]
  | succ n ih =>
    have tail := ih (pointer + 152#64)
    by_cases empty : markerAt p s pointer = 0#8 <;>
      simp [scanTrace, slotTrace, Selection.events, empty] <;> omega

theorem compute_length (p : Placement) (s : Machine) (base scratchAddr state : Address) :
    (computeTrace p s base scratchAddr state).length ≤ 365 := by
  have scan := scan_length p s base (state + 233136#64) 32
  by_cases zero : refreshAt p s state = 0#64 <;>
    simp [computeTrace, refreshTrace, Selection.events, zero] <;> omega

theorem finish_length (base result : Address) (s : Machine) :
    (payloadTrace base result ++ restoreTrace base s).length ≤ 8 := by
  by_cases zero : result = 0#64 <;> simp [payloadTrace, restoreTrace, zero]

theorem saved_values {p : Placement} {actual : Nat} {s : Machine} {base : Address}
    (data : CallEntryData p actual s base) : Nonempty (SavedValues s) := by
  obtain ⟨minimum, h0⟩ := data.saved 1 (by decide)
  obtain ⟨state, h1⟩ := data.saved 2 (by decide)
  obtain ⟨scratch, h10⟩ := data.saved 11 (by decide)
  exact ⟨⟨minimum, state, scratch, h0, h1, h10⟩⟩

theorem target_even {p : Placement} {actual : Nat} {s : Machine} {base : Address}
    (data : CallEntryData p actual s base) : Sail.BitVec.access (target base) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have aligned := data.actionAligned
  omega

/-- Every valid wakeup invocation terminates, with a finite instruction bound
and a unique first return. -/
theorem termination {p : Placement} {actual : Nat} {initial : Machine} {base : Address}
    (entry : FrameEntry p initial base) (data : CallEntryData p actual initial base) :
    ∃ t trace, Completed base initial t trace ∧ trace.length ≤ 554 ∧
      ∀ u other, Completed base initial u other → u = t ∧ other = trace := by
  obtain ⟨values⟩ := saved_values data
  have aligned := target_even data
  obtain ⟨before, after, actionTrace, t, result, body, leading, frame, sp, ra, arg, kind, size, memory,
    callee, action, actionResult, outReg, trailing, bodyEq, finalFrame, finalPC, finalRA, finalResult,
    savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ := run entry data values aligned
  let leadingTrace := prologueTrace base initial ++ [event base 5] ++
    computeTrace p (preparedState p base initial values) base (scratch initial) (statePointer p initial) ++
      [event base 30, event base 31, event base 32, event base 33]
  have complete : Completed base initial t ⟨leadingTrace, actionTrace, body⟩ :=
    .returned leading callee.pc action trailing finalPC
  obtain ⟨chosen, transcript, _, unique⟩ := completed_unique entry data values aligned
  obtain ⟨rfl, rfl⟩ := unique t _ complete
  refine ⟨_, _, complete, ?_, unique⟩
  have contract := RISCV64.discv5_action.equal
  obtain ⟨after', trace', _, bounded, actionUnique⟩ := contract.termination p actual before (target base) callee
  obtain ⟨_, traceEq⟩ := actionUnique after actionTrace action
  have actionSize : Discv5.Action.RISCV64.size before = 24 := by
    unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    change before.regs.get? .x12 = _ at size
    rw [size]
    rfl
  rw [actionSize] at bounded
  have actionBound : actionTrace.length ≤ 171 := by rw [traceEq]; omega
  have computeBound := compute_length p (preparedState p base initial values) base (scratch initial) (statePointer p initial)
  have finishBound := finish_length base result initial
  rw [bodyEq] at *
  simp only [Transcript.length, leadingTrace, List.length_append, List.length_cons, List.length_nil,
    prologueTrace] at *
  omega

end Discv5.Wakeup.RISCV64
