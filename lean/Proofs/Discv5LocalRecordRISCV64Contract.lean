import Proofs.Discv5LocalRecordRISCV64Public

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

theorem check_public (copy : CheckedCopy) : requirements.publicTrace := by
  intro p q s u base t v trace other left right pub ran peer
  exact traces_agree left right pub
    (execution_facts copy left ran).2 (execution_facts copy right peer).2

theorem equal_core (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ _ _ entry done => (execution_facts copy entry done).1.result
  abi := by
    intro p s base t trace entry done
    have facts := (execution_facts copy entry done).1
    exact ⟨facts.pc, facts.sp, facts.saved⟩
  memorySafety := by
    intro p s base t trace entry done
    obtain ⟨facts, shape⟩ := execution_facts copy entry done
    exact ⟨granted_trace copy entry shape, facts.frame.stable.2, facts.frame.outside⟩
  termination := by
    intro p s base entry
    obtain ⟨t, trace, done, bound, _, shape⟩ := run copy entry
    have first := no_early_return entry done shape
    exact ⟨t, trace, done, bound, first.1, first.2, fun _ _ other => other.unique entry done⟩
  concurrency := by
    constructor
    · intro p s base t trace entry done phys ⟨a, owned, eq⟩
      have facts := (execution_facts copy entry done).2
      exact ⟨a, footprint_protected (granted_trace copy entry facts) owned, eq⟩
    · intro p q s u base t trace left right pub _ ran
      obtain ⟨v, other, peer, _, facts, _⟩ := run copy right
      have same := check_public copy p q s u base t v trace other left right pub ran peer
      exact ⟨v, same.symm ▸ peer, facts.result⟩
  publicTrace := check_public copy
  disclosure := by
    intro p q s u base t v trace other left right pub ran peer
    have result := (execution_facts copy left ran).1
    have peerResult := (execution_facts copy right peer).1
    exact ⟨check_public copy p q s u base t v trace other left right pub ran peer,
      result.frame.outside, peerResult.frame.outside⟩
  timing := by
    intro a b p q s u base t v trace other left right pub ran peer
    exact congrArg (cost a b)
      (check_public copy p q s u base t v trace other left right pub ran peer)
  effects := fun _ _ _ _ _ entry done => (execution_facts copy entry done).1.frame.stable.1

end Discv5.LocalRecord.RISCV64
