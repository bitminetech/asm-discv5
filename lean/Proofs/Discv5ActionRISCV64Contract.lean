import Proofs.Discv5ActionRISCV64Reference
import Proofs.Discv5ActionRISCV64Safety
import Proofs.Discv5ActionRISCV64Public

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

structure Post (p : Placement) (base : Address) (s t : Machine) : Prop where
  result : Result p s t
  pointer : t.regs.get? .x10 = some (resultPointer p s)
  returnPC : t.regs.get? .PC = some (link s)
  stack : t.regs.get? .x2 = s.regs.get? .x2
  saved : ∀ i < 13, savedGpr t i = savedGpr s i
  body : ∀ event ∈ (canonicalTrace p s base).body, BodyGranted p base s event
  child : ∀ event ∈ (canonicalTrace p s base).child, ChildGranted p base s event
  ambient : Kept s t
  ram : RAMFrame p.ordinary s t

theorem canonical {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base) :
    ∃ t, Completed base s t (canonicalTrace p s base) ∧ Post p base s t := by
  by_cases fits : size s ≤ available p s
  · obtain ⟨v, enteredFrame, zero, ran, frame⟩ := successful_run callee entry fits
    obtain ⟨stack, saved⟩ := abi_restored (u := emitted p s base v) entry
    refine ⟨_, ran, ⟨reference_success callee entry enteredFrame fits zero, ?_, return_pc _ _ _, stack, saved,
      ?_, ?_, frame.stable.1, frame.stable.2⟩⟩
    · rw [resultPointer, if_pos fits, return_result]
      exact emitted_result _ _ _ _
    · simp only [canonicalTrace, if_pos fits, Transcript.body, List.mem_append]
      intro e seen
      rcases seen with (first | reserve) | (emit | rest)
      · exact prelude_granted entry e first
      · exact reserve_granted entry e reserve
      · exact emit_granted entry fits e emit
      · exact return_granted entry e rest
    · simpa only [canonicalTrace, if_pos fits, Transcript.child] using child_granted callee entry enteredFrame fits zero
  · have short := Nat.lt_of_not_ge fits
    obtain ⟨ran, frame⟩ := rejected_run entry short
    obtain ⟨stack, saved⟩ := abi_restored (u := afterCapacity p s base) entry
    refine ⟨_, ran, ⟨reference_rejected entry short, ?_, return_pc _ _ _, stack, saved, ?_, ?_,
      frame.stable.1, frame.stable.2⟩⟩
    · rw [resultPointer, if_neg fits, return_result]
      exact rejected_result _ _ _
    · simp only [canonicalTrace, if_neg fits, Transcript.body, List.mem_append]
      intro e seen
      rcases seen with before | after
      · exact prelude_granted entry e before
      · exact return_granted entry e after
    · simp [canonicalTrace, fits, Transcript.child]

theorem completed_facts {p : Placement} {extent : Nat} {s t : Machine} {base : Address} {trace : Transcript}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (done : Completed base s t trace) : trace = canonicalTrace p s base ∧ Post p base s t := by
  obtain ⟨u, ran, facts⟩ := canonical callee entry
  obtain ⟨state, traceEq⟩ := Completed.unique entry done ran
  exact ⟨traceEq, state.symm ▸ facts⟩

end Discv5.Action.RISCV64
