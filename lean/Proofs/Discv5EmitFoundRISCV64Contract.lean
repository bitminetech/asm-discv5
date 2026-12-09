import Proofs.Discv5EmitFoundRISCV64Native

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

structure Execution (p : Placement) (s t : Machine) : Prop where
  frame : Frame p s t
  pc : t.regs.get? .PC = some (link s)
  stack : t.regs.get? .x2 = s.regs.get? .x2
  registers : ∀ i < 13, savedGpr t i = savedGpr s i
  result : ∀ record, Cache p s record → Result p s t record
  outside : Unwritten p s t

theorem completed_unwritten {p : Placement} {s t : Machine} {actual : Nat} {base : Address} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (done : Completed base s t trace) :
    Unwritten p s t := by
  by_cases fits : Fits p s
  · obtain ⟨u, other, ran, _, _, _, _, _, _, outside⟩ := run_emitted_payload action copy entry fits
    have same := (Completed.unique action entry done ran).1
    rw [same]
    exact outside
  · obtain ⟨u, other, ran, _, unchanged, _⟩ := run_reject action entry fits
    have same := (Completed.unique action entry done ran).1
    rw [same]
    intro phys noStack _
    exact unchanged phys noStack

theorem execution_facts {p : Placement} {s t : Machine} {actual : Nat} {base : Address} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (done : Completed base s t trace) :
    Execution p s t ∧ TraceShape p s base trace := by
  obtain ⟨u, other, ran, _, result, frame, pc, stack, saved⟩ := run action copy entry
  obtain ⟨rfl, _⟩ := Completed.unique action entry done ran
  exact ⟨⟨frame, pc, stack, saved, result, completed_unwritten action copy entry ran⟩,
    completed_shape action copy entry done⟩

theorem check_public (action : CheckedAction) (copy : CheckedCopy) : requirements.publicTrace := by
  intro p q e f s u base t v trace other left right pub ran peer
  exact traces_agree action left right pub
    (completed_shape action copy left ran) (completed_shape action copy right peer)

theorem equal_core (action : CheckedAction) (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ _ _ _ entry done => (execution_facts action copy entry done).1.result
  abi := by
    intro p actual s base t trace entry done
    have facts := (execution_facts action copy entry done).1
    exact ⟨facts.pc, facts.stack, facts.registers⟩
  memorySafety := by
    intro p actual s base t trace entry done
    obtain ⟨facts, shape⟩ := execution_facts action copy entry done
    exact ⟨granted_trace action copy entry shape, facts.frame.stable.2, facts.outside⟩
  termination := by
    intro p size s base entry
    obtain ⟨t, trace, done, bound, _⟩ := run action copy entry
    have native := completed_native entry done
    exact ⟨t, trace, done, bound, native,
      fun _ _ prefixRun => native.extension prefixRun ((execution_facts action copy entry done).1.pc),
      fun _ _ other => other.unique action entry done⟩
  concurrency := by
    constructor
    · intro p size s base t trace entry done phys ⟨a, owned, eq⟩
      have shape := completed_shape action copy entry done
      exact ⟨a, footprint_protected (granted_trace action copy entry shape) owned, eq⟩
    · intro p q e f s u base t trace left right pub _ ran
      obtain ⟨v, other, peer, _, result, _⟩ := run action copy right
      have same := check_public action copy p q e f s u base t v trace other left right pub ran peer
      exact ⟨v, same.symm ▸ peer, result⟩
  publicTrace := check_public action copy
  disclosure := by
    intro p q e f s u base t v trace other left right pub ran peer
    exact ⟨check_public action copy p q e f s u base t v trace other left right pub ran peer,
      completed_unwritten action copy left ran, completed_unwritten action copy right peer⟩
  timing := by
    intro a b c d p q e f s u base t v trace other left right pub ran peer
    exact congrArg (comparableCost a b c d)
      (check_public action copy p q e f s u base t v trace other left right pub ran peer)
  effects := fun _ _ _ _ _ _ entry done => (execution_facts action copy entry done).1.frame.stable.1

end Discv5.EmitFound.RISCV64
