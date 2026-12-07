import Proofs.Discv5CandidateInsertARM64TraceGrants
import Proofs.Discv5CandidateInsertARM64Public

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

theorem baseline (equal : Discv5.Requirements.ByteEqual.ARM64.Expected) (find : CheckedFind)
    (closer : Discv5.Requirements.Closer.ARM64.Expected) (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ entry actual => (checked_execution equal find closer copy entry actual).output
  abi := fun _ _ _ entry actual => (checked_execution equal find closer copy entry actual).abi
  memorySafety := by
    intro s t trace entry actual
    have run := checked_execution equal find closer copy entry actual
    exact ⟨run.shape.symm ▸ trace_grants equal find entry, run.outside, run.frame.permissions⟩
  termination := fun _ entry => verified_termination equal find closer copy entry
  concurrency := by
    intro a b t trace ea eb same _ actual
    have left := checked_execution equal find closer copy ea actual
    obtain ⟨u, other, right⟩ := execute equal find closer copy eb
    have shape : trace = other := left.shape.trans ((canonical_trace_public same).trans right.shape.symm)
    exact ⟨u, shape.symm ▸ right.completed, right.output, right.outside⟩
  publicTrace := by
    intro a b u v left right ea eb same first second
    exact (checked_execution equal find closer copy ea first).shape.trans
      ((canonical_trace_public same).trans (checked_execution equal find closer copy eb second).shape.symm)
  disclosure := by
    intro a b u v left right ea eb same first second
    have runA := checked_execution equal find closer copy ea first
    have runB := checked_execution equal find closer copy eb second
    refine ⟨runA.shape.trans ((canonical_trace_public same).trans runB.shape.symm), ?_⟩
    have firstBit := runA.output.1
    have secondBit := runB.output.1
    rw [firstBit, secondBit, result_bit_public same]
  timing := by
    intro latency a b u v left right ea eb same first second
    have runA := checked_execution equal find closer copy ea first
    have runB := checked_execution equal find closer copy eb second
    exact congrArg (cost latency) (runA.shape.trans ((canonical_trace_public same).trans runB.shape.symm))
  effects := by
    intro s t trace entry actual
    have run := checked_execution equal find closer copy entry actual
    refine ⟨run.outside, run.io.1, run.io.2, ?_⟩
    intro e seen
    have granted := trace_grants equal find entry e (run.shape ▸ seen)
    simpa using granted.2.1 0 (by decide)

end Discv5.CandidateInsert.ARM64
