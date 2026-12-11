import Proofs.Discv5NodeAddRISCV64FunctionalContract

namespace Discv5.NodeAdd.RISCV64

open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

def CompletedTraceAgreement : Prop :=
  ∀ (p q : Placement) (a b : Machine) (base : Address) left right ta tb (ea eb : List Access),
    Entry p a base left → Entry q b base right → PublicEq p q a b left right →
    Completed base a ta ea → Completed base b tb eb → ea = eb

theorem publicTrace_from_completed
    (termination : requirements.termination) (compare : CompletedTraceAgreement) :
    requirements.publicTrace := by
  intro p q a b base left right ua ub ea eb entryA entryB pub prefixA prefixB length
  obtain ⟨ta, wholeA, doneA, _, _⟩ := termination p a base left entryA
  obtain ⟨tb, wholeB, doneB, _, _⟩ := termination q b base right entryB
  obtain ⟨afterA, _, splitA⟩ := doneA.1.completion_suffix prefixA doneA.2
  obtain ⟨afterB, _, splitB⟩ := doneB.1.completion_suffix prefixB doneB.2
  have same := compare p q a b base left right ta tb wholeA wholeB entryA entryB pub doneA doneB
  rw [splitA, splitB] at same
  have fixed := congrArg (List.take ea.length) same
  rw [List.take_left, List.take_left' length.symm] at fixed
  exact fixed

theorem timing_from_completed (compare : CompletedTraceAgreement) : requirements.timing := by
  intro charge p q a b base left right ta tb ea eb entryA entryB pub doneA doneB
  rw [compare p q a b base left right ta tb ea eb entryA entryB pub doneA doneB]

end Discv5.NodeAdd.RISCV64
