import Proofs.Discv5LocalRecordARM64Native
import Equal.Discv5CopyARM64

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
set_option Elab.async false
set_option maxRecDepth 7000

private theorem same_domains {s u : State} (pub : PublicEq s u) :
    stack s = stack u ∧ bufferLoan s = bufferLoan u := by
  constructor
  · simp only [stack, pub.sp]
  · simp only [bufferLoan, pub.buffer, pub.bound]

theorem prove (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ entry actual => (checked_contract copy entry actual).1
  abi := by
    intro s t trace entry actual
    obtain ⟨_, _, live, returned, sp, kept, _⟩ := checked_contract copy entry actual
    exact ⟨live, returned, sp, kept⟩
  memorySafety := memory_grants copy
  termination := by
    intro s entry
    obtain ⟨t, actual, length, _, _, _, returned, _⟩ := run copy entry
    have native := (invocation_native copy entry actual).1
    exact ⟨t, _, actual, length, native,
      fun _ _ other => complete_unique copy entry other actual,
      fun _ executed atReturn => first_return_unique executed atReturn native returned⟩
  concurrency := by
    intro s u t trace a b pub _ actual
    obtain ⟨v, executed, _, refines, _⟩ := run copy b
    have same := same_public_trace copy s u t v trace _ a b pub actual executed
    exact ⟨v, same.symm ▸ executed, refines⟩
  publicTrace := same_public_trace copy
  disclosure := by
    intro s u t v trace other a b pub actual executed
    have same := same_public_trace copy s u t v trace other a b pub actual executed
    have left := (checked_contract copy a actual).2.1
    have right := (checked_contract copy b executed).2.1
    obtain ⟨stackEq, bufferEq⟩ := same_domains pub
    refine ⟨same, fun addr stackOff bufOff => ⟨left.outside addr ?_, right.outside addr ?_⟩⟩
    · exact fun hit => hit.elim stackOff bufOff
    · exact fun hit => hit.elim (fun h => stackOff (stackEq.symm ▸ h)) (fun h => bufOff (bufferEq.symm ▸ h))
  timing := by
    intro body child s u t v trace other a b pub actual executed
    exact congrArg (cost body child) (same_public_trace copy s u t v trace other a b pub actual executed)
  effects := by
    intro s t trace entry actual
    have frame := (checked_contract copy entry actual).2.1
    refine ⟨(invocation_native copy entry actual).2, ?_⟩
    intro i hi
    obtain ⟨stackOff, outputOff⟩ := entry.retPreserved i hi
    exact frame.outside _ (fun hit => hit.elim stackOff outputOff)

end Discv5.LocalRecord.ARM64

theorem ARM64.discv5_local_record.equal : Discv5.Baseline.Equal Discv5.LocalRecord.ARM64.requirements :=
  Discv5.LocalRecord.ARM64.prove ARM64.discv5_copy.equal
