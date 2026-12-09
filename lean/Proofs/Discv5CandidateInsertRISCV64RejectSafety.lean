import Proofs.Discv5CandidateInsertRISCV64Native

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private theorem rejected_witness {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) (rejected : (result p s).1 = false) :
    ∃ trace final, Replay base (link s) s trace final ∧
      final.regs.get? .PC = some (link s) ∧ KnownTable p s final := by
  let isSelf := identifier (view p s) (localId p s) = identifier (view p s) (node s)
  let isKnown := alreadyKnown (readNode (view p s) (node s)) (active p s s)
  let index := remainingPosition p s 0 (count p s s)
  have indexPure : index = position (identifier (view p s) (lookup s))
      (readNode (view p s) (node s)) (active p s s) := position_model p s
  by_cases same : isSelf
  · obtain ⟨trace, final, run, _, pc, _, _, _, memory⟩ := reject_local entry checked same
    exact ⟨trace, final, run, pc, fun _ inside => lookup_byte_before_find entry memory inside⟩
  by_cases known : isKnown = true
  · obtain ⟨trace, final, run, _, pc, _, _, _, table⟩ := reject_duplicate entry checked same known
    exact ⟨trace, final, run, pc, table⟩
  have fresh : isKnown = false := by cases h : isKnown <;> simp_all
  obtain ⟨setupTrace, start, setup, cursor⟩ := scan_setup entry checked same fresh
  obtain ⟨scanTrace, ordered, scan, next⟩ := scan_order entry checked cursor (fuel := count p s s) (by omega)
  have bound : index ≤ count p s s := by
    rw [indexPure, ← active_length p s s]
    exact position_bound _ _ _
  obtain ⟨gateTrace, gated, gate, onward⟩ := capacity_gate entry next bound
  have notSelf : (identifier (view p s) (node s) == identifier (view p s) (localId p s)) = false := by
    apply beq_eq_false_iff_ne.mpr
    exact Ne.symm same
  by_cases permitted : index < capacity
  · have ref : result p s = (true, replaceAt p s index) := by
      unfold result reference
      rw [← indexPure]
      change (if ((identifier (view p s) (node s) == identifier (view p s) (localId p s)) || isKnown)
          || decide (capacity ≤ index) then _ else _) = _
      simp [notSelf, fresh, Nat.not_le_of_lt permitted, replaceAt]
    have accept : (result p s).1 = true := by rw [ref]
    exact (Bool.false_ne_true (rejected.symm.trans accept)).elim
  · rw [if_neg permitted] at onward
    obtain ⟨trace, final, native, _, pc, _, _, _, memory⟩ := rejected_exit entry onward.1 onward.2.1
    exact ⟨_, final, ((setup.append scan).append gate).append native, pc, onward.2.2.same memory⟩

/-- Rejection preserves the entire lookup loan, including inactive entries. -/
theorem rejected_preserves_lookup {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Checked) (run : Replay base (link s) s trace t)
    (returned : t.regs.get? .PC = some (link s)) (rejected : (result p s).1 = false) :
    KnownTable p s t := by
  obtain ⟨expected, final, witness, pc, table⟩ := rejected_witness entry checked rejected
  obtain ⟨same, _⟩ := (replay_native entry witness).unique_finished (replay_native entry run) pc returned
  cases same
  exact table

/-- A zero return preserves every lookup byte. -/
theorem zero_preserves_lookup {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Checked) (run : Replay base (link s) s trace t)
    (returned : t.regs.get? .PC = some (link s)) (zero : t.regs.get? .x10 = some 0) :
    KnownTable p s t := by
  obtain ⟨_, _, _, value, _⟩ := native_reference_universal entry checked run returned
  have refZero : (result p s).1 = false := by
    cases h : (result p s).1 with
    | false => rfl
    | true =>
      rw [h] at value
      have conflict := Option.some.inj (value.symm.trans zero)
      exact (by contradiction : False).elim
  exact rejected_preserves_lookup entry checked run returned refZero

/-- Caller-owned context, local ID, and incoming node remain unchanged. -/
theorem immutable_inputs {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Checked) (run : Replay base (link s) s trace t)
    (returned : t.regs.get? .PC = some (link s)) :
    ∀ a, (contextLoan s).Contains a ∨ (localLoan p s).Contains a ∨ (nodeLoan s).Contains a →
      (view p t).byteAt a = (view p s).byteAt a := by
  obtain ⟨frame, _, _, _, _⟩ := native_reference_universal entry checked run returned
  intro a loan
  apply frame.inputByte entry
  · rcases loan with context | hereLocal | node
    · exact .inl context
    · exact .inr (.inl hereLocal)
    · exact .inr (.inr (.inl node))
  · intro writable
    have apart := entry.stableSeparate a writable
    rcases loan with context | hereLocal | node
    · exact apart.1 context
    · exact apart.2.1 hereLocal
    · exact apart.2.2 node

end Discv5.CandidateInsert.RISCV64
