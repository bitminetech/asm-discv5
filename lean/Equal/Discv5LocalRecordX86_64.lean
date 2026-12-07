import Proofs.Discv5LocalRecordX86_64Grants
import Equal.Discv5CopyX86_64

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline

set_option Elab.async false
set_option maxRecDepth 7000

private theorem same_domains {s u : Cpu} (pub : PublicEq s u) :
    stack s = stack u ∧ bufferLoan s = bufferLoan u := by
  constructor
  · simp only [stack, pub.sp]
  · simp only [bufferLoan, pub.buffer, pub.capacity]

theorem prove (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ _ entry actual => (checked_contract copy entry actual).1
  abi := by
    intro g s t trace entry actual
    obtain ⟨_, _, live, returned, sp, kept, _⟩ := checked_contract copy entry actual
    exact ⟨live, returned, sp, kept⟩
  memorySafety := memory_grants copy
  termination := by
    intro g s entry
    obtain ⟨t, actual, length, _⟩ := run copy entry
    exact ⟨t, _, actual, length, fun _ _ other => complete_unique entry other actual⟩
  concurrency := by
    intro ga gb s u t trace a b pub _ actual
    obtain ⟨v, executed, _, refines, _⟩ := run copy b
    have same := same_public_trace copy ga gb s u t v trace _ a b pub actual executed
    exact ⟨v, same.symm ▸ executed, refines⟩
  publicTrace := same_public_trace copy
  disclosure := by
    intro ga gb s u t v trace other a b pub actual executed
    have same := same_public_trace copy ga gb s u t v trace other a b pub actual executed
    have left := (checked_contract copy a actual).2.1
    have right := (checked_contract copy b executed).2.1
    obtain ⟨stackEq, bufferEq⟩ := same_domains pub
    refine ⟨same, fun addr stackOff bufOff => ⟨left addr stackOff bufOff, right addr ?_ ?_⟩⟩
    · exact fun hit => stackOff (stackEq.symm ▸ hit)
    · exact fun hit => bufOff (bufferEq.symm ▸ hit)
  timing := by
    intro body child ga gb s u t v trace other a b pub actual executed
    exact congrArg (cost body child) (same_public_trace copy ga gb s u t v trace other a b pub actual executed)
  effects := by
    intro g s t trace entry actual
    obtain ⟨_, _, _, _, _, _, stable, oracle⟩ := checked_contract copy entry actual
    exact ⟨stable, oracle⟩

end Discv5.LocalRecord.X86_64

theorem X86_64.discv5_local_record.equal : Discv5.Baseline.Equal Discv5.LocalRecord.X86_64.requirements :=
  Discv5.LocalRecord.X86_64.prove X86_64.discv5_copy.equal
