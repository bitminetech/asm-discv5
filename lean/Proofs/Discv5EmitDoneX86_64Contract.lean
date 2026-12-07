import Proofs.Discv5EmitDoneX86_64Public
import Proofs.Discv5EmitDoneX86_64Grants

namespace Discv5.EmitDone.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 850000

theorem complete_contract (action : CheckedAction) (copy : CheckedCopy) {g : Grants}
    {actual : Nat} {s t : Cpu} {trace : Transcript} (entry : Entry g actual s) (executed : Completed s t trace) :
    CanonicalFacts s t trace := by
  obtain ⟨v, canonical, facts⟩ := run action copy entry
  obtain ⟨rfl, rfl⟩ := completed_unique action entry executed facts.completed
  exact facts

private theorem outside_result {s t : Cpu} (result : Result s t) (a : Address)
    (stack : ¬LocalWrite s a) (output : ¬(actionBytes s).Contains a) (used : ¬(usedWord s).Contains a) :
    t.mem.read a = s.mem.read a := by
  unfold Result at result
  split at result
  · exact result a stack
  · exact result.2 a stack output used

private theorem outside_peer {s u : Cpu} (pub : SamePublic s u) (a : Address)
    (frame : ¬ LocalWrite s a) (bytes : ¬(actionBytes s).Contains a) (count : ¬(usedWord s).Contains a) :
    ¬ LocalWrite u a ∧ ¬(actionBytes u).Contains a ∧ ¬(usedWord u).Contains a := by
  have output := output_public pub
  obtain ⟨_, sp, _, _, _, buffer, _, _⟩ := pub
  constructor
  · simpa only [LocalWrite, stack, actionStack, sp] using frame
  constructor
  · show ¬ (Region.mk (actionBytes u).base length).Contains a
    rw [← output]
    exact bytes
  · simpa only [usedWord, Discv5.Action.X86_64.countField, buffer] using count

theorem prove (action : CheckedAction) (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ _ _ entry executed => (complete_contract action copy entry executed).result
  abi := by
    intro g actual s t trace entry executed
    have facts := complete_contract action copy entry executed
    exact ⟨facts.live, facts.returned, facts.stack, facts.registers⟩
  memorySafety := memory_grants action copy
  termination := by
    intro g actual s entry
    obtain ⟨t, trace, facts⟩ := run action copy entry
    exact ⟨t, trace, facts.completed, facts.bound, fun _ _ other => completed_unique action entry other facts.completed⟩
  concurrency := by
    intro g actual s u t trace left right pub _ _ executed
    obtain ⟨v, other, facts⟩ := run action copy right
    have same := public_trace action copy g actual s u t v trace other left right pub executed facts.completed
    exact ⟨v, same.symm ▸ facts.completed, facts.result⟩
  publicTrace := public_trace action copy
  disclosure := by
    intro g actual s u t v trace other left right pub executed ran
    have eq := public_trace action copy g actual s u t v trace other left right pub executed ran
    have result := (complete_contract action copy left executed).result
    have result' := (complete_contract action copy right ran).result
    refine ⟨eq, ?_⟩
    intro a frame bytes count
    obtain ⟨frame', bytes', count'⟩ := outside_peer pub a frame bytes count
    exact ⟨outside_result result a frame bytes count, outside_result result' a frame' bytes' count'⟩
  timing := by
    intro body actionCost copyCost g actual s u t v trace other left right pub executed ran
    exact congrArg (publicCost body actionCost copyCost)
      (public_trace action copy g actual s u t v trace other left right pub executed ran)
  effects := fun _ _ _ _ _ entry executed => (complete_contract action copy entry executed).effects

end Discv5.EmitDone.X86_64
