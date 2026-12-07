import Proofs.Discv5LookupDistancesRISCV64Run

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link pointer rightPointer nodePrefix readNodeId idByte byteLoan)
open Discv5.Bucket.RISCV64 (Placement view slotAddress)

theorem public_loans {p q : Placement} {base : Address} {s u : Machine}
    (entry : Entry p s base) (args : SameArguments s u) (loan : StableLoan p q base s u) : SamePublic p q s u := by
  refine ⟨args, fun i fit => ⟨?_, ?_⟩⟩
  · rw [← args.1]
    exact loan _ (.inr (.inl (.inl (loan_byte entry.leftValid rfl fit))))
  · rw [← args.2.1]
    exact loan _ (.inr (.inl (.inr (loan_byte entry.rightValid rfl fit))))

theorem public_distance {p q : Placement} {s u : Machine} (inputs : SamePublic p q s u) :
    measuredDistance p s = measuredDistance q u := by
  have left : recordedTarget p s = recordedTarget q u := node_agrees (fun i hi => (inputs.2 i hi).1)
  have right : recordedRemote p s = recordedRemote q u := node_agrees (fun i hi => (inputs.2 i hi).2)
  unfold measuredDistance
  rw [left, right]

theorem public_result {p q : Placement} {s u : Machine} (inputs : SamePublic p q s u) :
    reference (recordedTarget p s) (recordedRemote p s) = reference (recordedTarget q u) (recordedRemote q u) :=
  congrArg (fun d => (pack (distances d), BitVec.ofNat 64 (distances d).length)) (public_distance inputs)

theorem public_child {p q : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (other : Entry q u base) (inputs : SamePublic p q s u) :
    Discv5.LogDistance.RISCV64.SamePublic (view p (entered p s base)) (view q (entered q u base))
      (entered p s base) (entered q u base) := by
  have left := (congrArg Region.base (entered_view_left p s base)).trans
    (inputs.1.1.trans (congrArg Region.base (entered_view_left q u base)).symm)
  have right := (congrArg Region.base (entered_view_right p s base)).trans
    (inputs.1.2.1.trans (congrArg Region.base (entered_view_right q u base)).symm)
  have address : (stack s).base = (stack u).base := by
    change stackPointer s - 112#64 = stackPointer u - 112#64
    rw [inputs.1.2.2.1]
  refine ⟨⟨left, right, (entered_view_link p s base).trans (entered_view_link q u base).symm, ?_⟩, ?_⟩
  · exact (entered_sp p s base).trans ((congrArg some address).trans (entered_sp q u base).symm)
  · intro i fit
    exact ⟨(child_left_byte entry i fit).trans ((inputs.2 i fit).1.trans (child_left_byte other i fit).symm),
      (child_right_byte entry i fit).trans ((inputs.2 i fit).2.trans (child_right_byte other i fit).symm)⟩

private theorem public_entry_trace {s u : Machine} (same : stackPointer s = stackPointer u) (base : Address) :
    entryTrace s base = entryTrace u base := by
  have slot (i : Nat) : slotAddress s i = slotAddress u i := by
    change (stackPointer s - 112#64) + BitVec.ofNat 64 (8 * i) =
      (stackPointer u - 112#64) + BitVec.ofNat 64 (8 * i)
    rw [same]
  have equal (n : Nat) : spillTrace s base n = spillTrace u base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases h : n < 13 <;> simp [spillTrace, h, ih, slot]
  simp only [entryTrace, equal]

private theorem public_exit_trace {s u : Machine} (same : stackPointer s = stackPointer u) (base : Address) :
    exitTrace s base = exitTrace u base := by
  have slot (i : Nat) : slotAddress s i = slotAddress u i := by
    change (stackPointer s - 112#64) + BitVec.ofNat 64 (8 * i) =
      (stackPointer u - 112#64) + BitVec.ofNat 64 (8 * i)
    rw [same]
  simp only [exitTrace, restoreTrace, slot]

theorem same_trace (logProof : Discv5.LogDistance.RISCV64.EqualStatement)
    {p q : Placement} {s u t v : Machine} {base : Address} {a b : Transcript}
    (entry : Entry p s base) (other : Entry q u base) (inputs : SamePublic p q s u)
    (left : Completed base s t a) (right : Completed base u v b) : a = b := by
  obtain ⟨t₀, a₀, runA⟩ := run_lookup logProof entry
  obtain ⟨v₀, b₀, runB⟩ := run_lookup logProof other
  have leftEq := (complete_unique logProof entry left runA.completed).2
  have rightEq := (complete_unique logProof other right runB.completed).2
  subst a
  subst b
  obtain ⟨amid, pathA, beginA, childA, controlA, endA⟩ := runA.traces
  obtain ⟨bmid, pathB, beginB, childB, controlB, endB⟩ := runB.traces
  have childEq := logProof.publicTrace _ _ _ _ _ amid bmid _ _ (callee_entry entry) (callee_entry other)
    (public_child entry other inputs) childA childB
  have before := beginA.trans ((public_entry_trace inputs.1.2.2.1 base).trans beginB.symm)
  rw [public_distance inputs] at controlA
  have samePath := Option.some.inj (controlA.symm.trans controlB)
  have after := endA.trans (by rw [samePath, public_exit_trace inputs.1.2.2.1 base, ← endB])
  cases a₀
  cases b₀
  congr

end Discv5.LookupDistances.RISCV64
