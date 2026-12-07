import Proofs.Discv5IPFitsARM64Prepare
import Proofs.Discv5IPFitsARM64Restore

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

theorem accept {initial current : State} (entry : Entry initial) (cursor : Cursor initial 65 current) :
    ∃ t trace, Replay initial.pc (returnPC initial) current trace t ∧
      Restored initial t ∧ t.readReg64 .x0 = 1 := by
  obtain ⟨one, next⟩ := cursor.constantAt (j := 66) entry 0 1 (by decide) (by decide) rfl rfl
  obtain ⟨t, tail, restored, result⟩ := finish entry next
  exact ⟨t, _, one.append tail, restored, result.trans (write_same _ _ _ _ (by decide))⟩

theorem bypass_unlimited {s : State} (entry : Entry s) (disabled : limitsDisabled s = true) :
    ∃ t trace, Replay s.pc (returnPC s) s trace t ∧
      StepsUntil (program s.pc) (fun current => current.pc = returnPC s) s t ∧
      Restored s t ∧ t.readReg64 .x0 = result s := by
  obtain ⟨head, _, setup, cursor, args, _, _, _⟩ := prepare_arguments entry
  obtain ⟨current, _, guard, atBranch, _, _, _, _⟩ := limits_guard entry cursor args
  have accepted : Cursor s 65 current := by simpa only [disabled, if_true] using atBranch
  obtain ⟨t, _, tail, restored, one⟩ := accept entry accepted
  have bypass : (policy s).bypass (endpoint s.mem (candidateBase s)) = true := by
    have noLimits : ((policy s).tableLimit == 0 && (policy s).bucketLimit == 0) = true := by
      rw [Bool.and_comm]
      exact disabled
    simp only [Policy.bypass, noLimits, Bool.true_or]
  have expected : result s = 1 := by simp [result, reference, bypass]
  let run := setup.append (guard.append tail)
  exact ⟨t, _, run, run.native, restored, one.trans expected.symm⟩

end Discv5.IPFits.ARM64
