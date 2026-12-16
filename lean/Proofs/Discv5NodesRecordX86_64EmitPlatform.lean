import Proofs.Discv5ActionX86_64Run
import Proofs.Discv5NodesRecordX86_64FindFrame

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.Action.X86_64
open Discv5.NodeAdd.X86_64 (platformState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1900000

private def actionState := platformState


private theorem return_actionState (s u : Cpu) : actionState (returned s u) = actionState u := by
  dsimp only [actionState, platformState, returned, registerAt, popState, gapRemoved, arithmeticAt, Flags.add, Flags.fromResult]

private theorem kept_actionState (u : Cpu) : actionState (Discv5.Zero.X86_64.kept u) = actionState u := by
  dsimp only [actionState, platformState, Discv5.Zero.X86_64.kept]

private theorem emitted_actionState (s : Cpu) : actionState (emitted s) = actionState (zeroedState s) := by
  dsimp only [actionState, platformState, emitted, withKind, withSize, registerAt]

private theorem original_actionState (s : Cpu) :
    actionState (firstBranch s) = actionState s ∧ actionState (entered s) = actionState s := by
  constructor <;>
    dsimp only [actionState, platformState, entered, secondArg, firstArg, storedCount, updatedCount, reservedAddress,
      firstBranch, comparison, clearedResult, subtractedCount, subtractedHeader, readHeader, copiedArgs,
      arithmeticAt, registerAt, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush,
      Flags.add, Flags.sub, Flags.logic, Flags.fromResult]

theorem action_platform (checked : Equal Action.X86_64.requirements)
    (callee : Equal Zero.X86_64.requirements) {g : Action.X86_64.Grants} {extent : Nat} {s t : Cpu}
    {trace : Action.X86_64.Transcript} (entry : Action.X86_64.Entry g extent s)
    (run : Action.X86_64.Completed s t trace) : platformState t = platformState s := by
  obtain ⟨z,events,_,_,unique⟩ := checked.termination g extent s entry
  rw [(unique _ _ run).1,← (unique _ _ (canonical_run callee entry).1).1]
  have unchanged : actionState (epilogueStart s) = actionState s := by
    by_cases enough : size s ≤ available s
    · rw [epilogueStart, if_pos enough, emitted_actionState]
      have kept : Discv5.Zero.X86_64.kept (zeroedState s) = Discv5.Zero.X86_64.kept (entered s) :=
        (callee.abi g (entered s) (zeroedState s) (zeroTrace s) (zero_entry entry enough) (zero_run entry enough)).1
      have projected := (kept_actionState (zeroedState s)).symm.trans
        ((congrArg actionState kept).trans (kept_actionState (entered s)))
      exact projected.trans (original_actionState s).2
    · rw [epilogueStart, if_neg enough]
      exact (original_actionState s).1
  have same := (return_actionState s (epilogueStart s)).trans unchanged
  exact same

end Discv5.NodesRecord.X86_64
